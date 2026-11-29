import Mathlib

namespace H3Cutoff
open Finset
open scoped BigOperators

def weight (k z : ℕ) : ℚ := ((z : ℚ) + 1) / (z - 2 - (k : ℚ))

def mass (k : ℕ) (T : Finset ℕ) : ℚ := ∏ z ∈ T, weight k z

private theorem complement_product (U : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ z ∈ U, 0 ≤ f z ∧ f z ≤ 1) :
    1 - ∑ z ∈ U, f z ≤ ∏ z ∈ U, (1 - f z) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a U ha ih =>
    obtain ⟨ha0, ha1⟩ := hf a (mem_insert_self ..)
    have hU := ih (fun z hz => hf z (mem_insert_of_mem hz))
    have hs : 0 ≤ ∑ z ∈ U, f z := sum_nonneg (fun z hz => (hf z (mem_insert_of_mem hz)).1)
    rw [sum_insert ha, prod_insert ha]
    have hr := mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr ha1)
    nlinarith [mul_nonneg ha0 hs]

/-- 已知一个前缀的乘积时，坏集必须有多大的剩余倒数和。 -/
theorem residual_sum {S T : Finset ℕ} (hT : T ⊆ S)
    (hs : ∀ z ∈ S, S.card + 3 ≤ z) (hbad : 2101 / 2097 < mass S.card S) :
    1 - mass S.card T / (2101 / 2097) <
      ∑ z ∈ S \ T, ((S.card : ℚ) + 3) / (z + 1 : ℚ) := by
  let U := S \ T
  let f (z : ℕ) : ℚ := ((S.card : ℚ) + 3) / (z + 1 : ℚ)
  have hzpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hs z hz
    linarith
  have hf (z : ℕ) (hz : z ∈ U) : 0 ≤ f z ∧ f z ≤ 1 := by
    have hz' := hzpos z (mem_sdiff.mp hz).1
    dsimp [f]; constructor
    · positivity
    · apply (div_le_one (by positivity)).2; linarith
  have heq (z : ℕ) (hz : z ∈ U) : 1 - f z = (weight S.card z)⁻¹ := by
    have hz' := hzpos z (mem_sdiff.mp hz).1
    dsimp [f,weight]; rw [inv_div]; field_simp; ring
  have hp := complement_product U f hf
  have hw : (∏ z ∈ U, (1 - f z)) = (mass S.card U)⁻¹ := by
    simpa only [mass, prod_inv_distrib] using prod_congr rfl heq
  rw [hw] at hp
  have hmul : mass S.card U * mass S.card T = mass S.card S := prod_sdiff hT
  have hpos : 0 < mass S.card U := by
    apply prod_pos; intro z hz
    exact div_pos (by positivity) (hzpos z (mem_sdiff.mp hz).1)
  have hstrict : (mass S.card U)⁻¹ < mass S.card T / (2101 / 2097) := by
    rw [inv_eq_one_div, div_lt_div_iff₀ hpos (by norm_num)]; rw [one_mul, mul_comm, hmul]; exact hbad
  change 1 - mass S.card T / (2101 / 2097) < ∑ z ∈ U, f z
  linarith

/-- 只要前缀不足阈值，下一个最小素数就有显式上界。 -/
theorem next_witness {S T : Finset ℕ} (hT : T ⊆ S)
    (hs : ∀ z ∈ S, S.card + 3 ≤ z) (hbad : 2101 / 2097 < mass S.card S)
    (hprefix : mass S.card T < 2101 / 2097) :
    ∃ z ∈ S \ T, (z + 1 : ℚ) * (1 - mass S.card T / (2101 / 2097)) <
      (((S \ T).card : ℚ) * ((S.card : ℚ) + 3)) := by
  let U := S \ T
  let d := 1 - mass S.card T / (2101 / 2097)
  have hd : 0 < d := by dsimp [d]; linarith
  have hsum := residual_sum hT hs hbad
  change d < ∑ z ∈ U, ((S.card : ℚ) + 3) / (z + 1 : ℚ) at hsum
  have hUne : U.Nonempty := by
    by_contra hn; rw [not_nonempty_iff_eq_empty.mp hn] at hsum; simp at hsum; linarith
  have hr : 0 < (U.card : ℚ) := by exact_mod_cast card_pos.mpr hUne
  by_contra! hn
  have hle (z : ℕ) (hz : z ∈ U) : ((S.card : ℚ) + 3) / (z + 1 : ℚ) ≤ d / U.card := by
    apply (div_le_div_iff₀ (by positivity) hr).2
    simpa [d,U,mul_comm] using hn z hz
  have hh := sum_le_sum hle
  simp only [sum_const, nsmul_eq_mul] at hh
  have heq : (U.card : ℚ) * (d / U.card) = d := by field_simp
  linarith

def numerator (T : Finset ℕ) := ∏ z ∈ T, (z + 1)
def denominator (k : ℕ) (T : Finset ℕ) := ∏ z ∈ T, (z - (k + 2))

private theorem fraction {T : Finset ℕ} {k : ℕ} (hs : ∀ z ∈ T, k + 3 ≤ z) :
    mass k T = (numerator T : ℚ) / denominator k T ∧ 0 < denominator k T := by
  refine ⟨?_, Finset.prod_pos (fun z hz => Nat.sub_pos_of_lt (by have := hs z hz; omega))⟩
  simp only [mass, numerator, denominator, Nat.cast_prod, Nat.cast_add_one, ← prod_div_distrib]
  apply prod_congr rfl; intro z hz
  have h := hs z hz
  rw [Nat.cast_sub (by omega : k + 2 ≤ z), Nat.cast_add, Nat.cast_ofNat]
  dsimp [weight]; congr 1; ring

/-- 前缀的整数差额给出可直接枚举的下一素数严格界。 -/
theorem next_integer {S T : Finset ℕ} (hT : T ⊆ S)
    (hs : ∀ z ∈ S, S.card + 3 ≤ z) (hbad : 2101 / 2097 < mass S.card S)
    (hprefix : mass S.card T < 2101 / 2097) :
    ∃ z ∈ S \ T, (z + 1) * (2101 * denominator S.card T - 2097 * numerator T) <
      2101 * denominator S.card T * (S \ T).card * (S.card + 3) := by
  obtain ⟨z,hz,hzr⟩ := next_witness hT hs hbad hprefix
  refine ⟨z,hz,?_⟩
  obtain ⟨hfrac,hD⟩ := fraction (T := T) (fun z hz => hs z (hT hz))
  rw [hfrac,div_lt_div_iff₀ (by exact_mod_cast hD) (by norm_num)] at hprefix
  have hgap : 2097 * numerator T ≤ 2101 * denominator S.card T := by
    exact_mod_cast (show (2097 : ℚ) * numerator T ≤ 2101 * denominator S.card T by linarith)
  rw [hfrac] at hzr
  have hDr : (0 : ℚ) < denominator S.card T := by exact_mod_cast hD
  have heq : 1 - (numerator T : ℚ) / denominator S.card T / (2101 / 2097) =
    (2101 * denominator S.card T - 2097 * numerator T : ℚ) / (2101 * denominator S.card T) := by
    field_simp
  rw [heq, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hzr
  apply Nat.cast_lt (α := ℚ) |>.mp
  push_cast [Nat.cast_sub hgap]; linarith

def pairBad (p q : ℕ) : Prop :=
  ¬ ((128 ≤ p ∧ 128 ≤ q ∧ 5 ≤ p ∧ 5 ≤ q) ∧
      weight 2 p * weight 2 q ≤ 2101 / 2097)

theorem pairBad_iff_original {p q : ℕ} (hpq : p < q) :
    pairBad p q ↔ ¬ ((∀ z ∈ ({p,q} : Finset ℕ), 128 ≤ z ∧ ({p,q} : Finset ℕ).card + 3 ≤ z) ∧
      (∏ z ∈ ({p,q} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - (({p,q} : Finset ℕ).card : ℚ)))) ≤ 2101 / 2097) := by
  simp [pairBad,weight,hpq.ne,and_left_comm,and_comm,and_assoc,div_mul_div_comm]

/- 两素数的整数等价式与粗界 q ≤ 890890 有现成先例：@ChristFollower873461，
`reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R2.lean` 中的 `pair_iff` 及其后续证明。
下文保留自足证明，并把抽象坏集的素数端点和可达实例单独列出。 -/
private theorem pair_cross {p q : ℕ} (hp : 128 ≤ p) (hpq : p ≤ q) :
    pairBad p q ↔ 4 * p * q + 31519 < 10501 * (p + q) := by
  have hq := hp.trans hpq
  simp [pairBad,hp,hq,show 5 ≤ p by omega,show 5 ≤ q by omega,weight,div_mul_div_comm]
  have hpr : (128 : ℚ) ≤ p := by exact_mod_cast hp
  have hqr : (128 : ℚ) ≤ q := by exact_mod_cast hq
  rw [div_lt_div_iff₀ (by norm_num) (mul_pos (by linarith) (by linarith))]
  calc
    _ ↔ (4 : ℚ) * p * q + 31519 < 10501 * ((p : ℚ) + q) := by constructor <;> intro h <;> nlinarith
    _ ↔ _ := by norm_cast

/-- 阈值以下的一个素数自动使任意尾项变坏。 -/
theorem short_ray {p q : ℕ} (hp : p ≤ 2621) (hpq : p ≤ q) : pairBad p q := by
  by_cases hs : 128 ≤ p
  · apply (pair_cross hs hpq).2
    nlinarith [Nat.mul_le_mul_right q (show 4 * p ≤ 10501 by omega)]
  · simp [pairBad,hs]

/-- 排除短射线后，有限核的两个坐标都有可达到的统一上界。 -/
theorem pair_core {p q : ℕ} (hprime : p.Prime) (hqprime : q.Prime)
    (hshort : 2621 < p) (hpq : p < q) (hb : pairBad p q) :
    2633 ≤ p ∧ p ≤ 5237 ∧ q ≤ 890887 := by
  have hlow : 2633 ≤ p := by
    by_contra! h; interval_cases p <;> norm_num at hprime
  have hc := (pair_cross (by omega) hpq.le).1 hb
  have hmax : q ≤ 890890 := by
    by_contra! h
    nlinarith [Nat.zero_le ((p - 2633) * (q - 890891)),
      Nat.sub_add_cancel hlow, Nat.sub_add_cancel (show 890891 ≤ q by omega),
      Nat.mul_le_mul (show 4 * 2633 ≤ 4 * p by omega) (show 890891 ≤ q by omega)]
  have hsmall : p ≤ 5251 := by
    by_contra! h
    have hb' : (0 : ℤ) ≤ ((p : ℤ) - 5252) * ((q : ℤ) - 5252) :=
      mul_nonneg (by exact_mod_cast (show (5252 : ℤ) ≤ (p : ℤ) by omega) |> sub_nonneg.mpr) (by omega)
    zify at hc
    nlinarith [show (5252 : ℤ) ≤ (p : ℤ) by omega, show (5252 : ℤ) ≤ (q : ℤ) by omega]
  refine ⟨hlow, ?_, ?_⟩
  · by_contra! h; interval_cases p <;> norm_num at hprime
  · by_contra! h; interval_cases q <;> norm_num at hqprime

theorem sharp_pair_examples :
    (Nat.Prime 2633 ∧ Nat.Prime 890887 ∧ pairBad 2633 890887) ∧
    (Nat.Prime 5237 ∧ Nat.Prime 5261 ∧ pairBad 5237 5261) := by
  norm_num [pairBad,weight]

def cutoff (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (cutoff k i) (2101 * (cutoff k i + 1) ^ k * k * (k + 3))

private theorem cutoff_mono (k : ℕ) : Monotone (cutoff k) :=
  monotone_nat_of_le_succ (fun _ => le_max_left ..)

/-- 对每个固定的基数，可在一个显式有限区间内找到越过阈值的证书。
前缀恰等阈值时，非空的尾部是严格越过阈值的证书。 -/
theorem bounded_certificate {S : Finset ℕ} (hs : ∀ z ∈ S, S.card + 3 ≤ z)
    (hbad : 2101 / 2097 < mass S.card S) :
    ∃ T ⊆ S, (∀ z ∈ T, z ≤ cutoff S.card S.card) ∧
      (2101 / 2097 < mass S.card T ∨ (mass S.card T = 2101 / 2097 ∧ T ≠ S)) := by
  let k := S.card
  have aux (r : ℕ) : ∀ T ⊆ S, (S \ T).card = r →
      (∀ z ∈ T, z ≤ cutoff k T.card) →
      ∃ V ⊆ S, (∀ z ∈ V, z ≤ cutoff k k) ∧
        (2101 / 2097 < mass k V ∨ (mass k V = 2101 / 2097 ∧ V ≠ S)) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro T hT hr hbound
      have hc : T.card ≤ k := card_le_card hT
      rcases lt_trichotomy (mass k T) (2101 / 2097) with hlt | heq | hgt
      · obtain ⟨z,hz,hh⟩ := next_integer hT hs hbad hlt
        have hgap : 1 ≤ 2101 * denominator k T - 2097 * numerator T := by
          by_contra! h
          have hfrac := fraction (T := T) (fun z hz => hs z (hT hz))
          change mass S.card T < _ at hlt
          rw [hfrac.1, div_lt_div_iff₀ (by exact_mod_cast hfrac.2) (by norm_num)] at hlt
          have hlt' : 2097 * numerator T < 2101 * denominator k T := by
            dsimp [k]; exact_mod_cast (show (2097 : ℚ) * numerator T < 2101 * denominator S.card T by linarith)
          omega
        have hD : denominator k T ≤ (cutoff k T.card + 1) ^ k := by
          calc
            _ ≤ ∏ _z ∈ T, (cutoff k T.card + 1) := by
              apply prod_le_prod'; intro t ht; exact (Nat.sub_le ..).trans (by have := hbound t ht; omega)
            _ = (cutoff k T.card + 1) ^ T.card := by simp
            _ ≤ _ := Nat.pow_le_pow_right (by omega) hc
        have hrk : (S \ T).card ≤ k := card_le_card sdiff_subset
        have hzbig : z ≤ cutoff k (T.card + 1) := by
          have hl : z + 1 ≤ (z + 1) * (2101 * denominator k T - 2097 * numerator T) :=
            Nat.le_mul_of_pos_right _ hgap
          have hu := Nat.mul_le_mul_right (k+3) (Nat.mul_le_mul (Nat.mul_le_mul_left 2101 hD) hrk)
          apply le_trans _ (le_max_right ..)
          exact (Nat.le_succ z).trans (hl.trans (hh.le.trans hu))
        have hzt := (mem_sdiff.mp hz).2
        have hzS := (mem_sdiff.mp hz).1
        have hTi : insert z T ⊆ S := insert_subset hzS hT
        apply ih (S \ insert z T).card (by rw [← hr,card_sdiff_of_subset hTi,card_sdiff_of_subset hT,card_insert_of_notMem hzt]; have := card_le_card hTi; rw [card_insert_of_notMem hzt] at this; omega) _ hTi rfl
        intro t ht; rw [card_insert_of_notMem hzt]; rcases mem_insert.mp ht with rfl | ht
        · exact hzbig
        · exact (hbound t ht).trans (le_max_left ..)
      · refine ⟨T,hT,fun z hz => (hbound z hz).trans (cutoff_mono k hc),Or.inr ⟨heq,?_⟩⟩
        rintro rfl; exact (ne_of_gt hbad) heq
      · exact ⟨T,hT,fun z hz => (hbound z hz).trans (cutoff_mono k hc),Or.inl hgt⟩
  exact aux _ ∅ (empty_subset _) rfl (by simp)

private theorem mass_mono {k : ℕ} {S T : Finset ℕ} (hT : T ⊆ S)
    (hs : ∀ z ∈ S, k+3 ≤ z) :
    mass k T ≤ mass k S ∧ (T ≠ S → mass k T < mass k S) := by
  have hf (z : ℕ) (hz : z ∈ S) : 1 < weight k z := by
    have h : (k : ℚ) + 3 ≤ z := by exact_mod_cast hs z hz
    apply (one_lt_div (by linarith)).2; linarith
  have weak (V : Finset ℕ) (hv : V ⊆ S) : mass k V ≤ mass k S :=
    prod_le_prod_of_subset_of_one_le hv (fun z hz => zero_le_one.trans (hf z (hv hz)).le)
      (fun z hz _ => (hf z hz).le)
  refine ⟨weak T hT,?_⟩
  intro hn
  obtain ⟨z,hz,hzT⟩ := Finset.not_subset.mp (show ¬ S ⊆ T from fun hh => hn (Subset.antisymm hT hh))
  apply lt_of_lt_of_le _ (weak (insert z T) (insert_subset hz hT))
  have hpos : 0 < mass k T := prod_pos (fun t ht => zero_lt_one.trans (hf t (hT ht)))
  simpa only [mass,prod_insert hzT] using lt_mul_of_one_lt_left hpos (hf z hz)

def trunc (S : Finset ℕ) := S.filter (· ≤ cutoff S.card S.card)

/-- 对固定基数，所有超出截断的项只需记录是否有一项存在。 -/
theorem truncation_iff {S : Finset ℕ} (hs : ∀ z ∈ S, S.card + 3 ≤ z) :
    2101 / 2097 < mass S.card S ↔
      2101 / 2097 < mass S.card (trunc S) ∨
      (mass S.card (trunc S) = 2101 / 2097 ∧ (trunc S).card < S.card) := by
  have hsub : trunc S ⊆ S := filter_subset ..
  constructor
  · intro hbad
    obtain ⟨T,hT,hb,hd⟩ := bounded_certificate hs hbad
    have hi : T ⊆ trunc S := fun z hz => mem_filter.mpr ⟨hT hz,hb z hz⟩
    have hm := (mass_mono hi (fun z hz => hs z (hsub hz))).1
    rcases hd with h | ⟨h,_⟩
    · exact Or.inl (h.trans_le hm)
    · rcases lt_or_eq_of_le (h ▸ hm) with h' | he
      · exact Or.inl h'
      · refine Or.inr ⟨he.symm,card_lt_card (ssubset_of_subset_of_ne hsub ?_)⟩
        intro heq; rw [heq] at he; exact hbad.ne he
  · rintro (h | ⟨h,hm⟩)
    · exact h.trans_le (mass_mono hsub hs).1
    · rw [← h]; apply (mass_mono hsub hs).2; intro he; rw [he] at hm; omega

/-- 可直接重写原 H3 的坏集假设。若大小条件本身失败，不施用乘积判据。 -/
theorem h3_bad_iff {S : Finset ℕ} :
    (¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      (∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 2101 / 2097)) ↔
    (∃ z ∈ S, z < 128 ∨ z < S.card + 3) ∨
      2101 / 2097 < mass S.card (trunc S) ∨
      (mass S.card (trunc S) = 2101 / 2097 ∧ (trunc S).card < S.card) := by
  by_cases h : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z
  · have hx : ¬ ∃ z ∈ S, z < 128 ∨ z < S.card + 3 := by
      rintro ⟨z,hz,hz'⟩; obtain ⟨ha,hb⟩ := h z hz; omega
    simp only [hx, false_or]
    have ht := truncation_iff (fun z hz => (h z hz).2)
    exact ⟨fun hb => ht.mp (lt_of_not_ge (fun hh => hb ⟨h,hh⟩)),
      fun hb hh => (not_le_of_gt (ht.mpr hb)) hh.2⟩
  · have hx : ∃ z ∈ S, z < 128 ∨ z < S.card + 3 := by
      by_contra! hn; exact h (fun z hz => hn z hz)
    simp [h,hx]

end H3Cutoff
