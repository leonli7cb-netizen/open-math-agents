import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib

/-! 任意偶数规模的局部平衡构造；模五障碍排除真正的酉完全性。 -/

namespace H3LocalObstruction

open scoped BigOperators

def Good (T : Finset ℕ) := ∀ p ∈ T, Nat.Prime p ∧ 19 < p

def nValue (k : ℕ) (T : Finset ℕ) : ℕ := 2^k * 19^3 * ∏ p ∈ T, p^2

def lhs (k : ℕ) (T : Finset ℕ) : ℕ := (1+2^k) * (1+19^3) * ∏ p ∈ T, (1+p^2)

theorem exists_good (m : ℕ) : ∃ T : Finset ℕ, T.card = m ∧ Good T := by
  induction m with
  | zero => exact ⟨∅, rfl, by simp [Good]⟩
  | succ m ih =>
    obtain ⟨T, hc, hT⟩ := ih
    obtain ⟨p, hb, hp⟩ := Nat.exists_infinite_primes (T.sup id + 20)
    have hout : p ∉ T := by
      intro h
      have hh : id p ≤ T.sup id := Finset.le_sup h
      change p ≤ T.sup id at hh
      omega
    refine ⟨insert p T, by simp [hout, hc], ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact ⟨hp, by omega⟩
    · exact hT q hq

private theorem avoid {p d : ℕ} (hp : Nat.Prime p) (h : 19 < p) (h₁ : 1 < d) (h₂ : d ≤ 19) : ¬ d ∣ p := by
  rw [Nat.dvd_prime hp]; omega

private theorem vtwo_one {x : ℕ} (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x ≠ 0 := by omega
  have hlo := (Nat.prime_two.dvd_iff_one_le_factorization hx).mp (by omega)
  have hhi : ¬ 2 ≤ x.factorization 2 := by
    rw [← Nat.prime_two.pow_dvd_iff_le_factorization hx]
    norm_num; omega
  omega

private theorem square_data {p : ℕ} (hp : Nat.Prime p) (hlt : 19 < p) :
    (1+p^2).factorization 2 = 1 ∧ p^2 ≡ 1 [MOD 3] := by
  have h2 := avoid hp hlt (d := 2) (by decide) (by decide)
  have h3 := avoid hp hlt (d := 3) (by decide) (by decide)
  constructor
  · apply vtwo_one
    have hh : p%4 = 1 ∨ p%4 = 3 := by omega
    rw [Nat.add_mod, pow_two, Nat.mul_mod]
    rcases hh with h | h <;> simp [h]
  · have hh : p%3 = 1 ∨ p%3 = 2 := by omega
    change p^2 % 3 = 1
    rw [pow_two, Nat.mul_mod]; rcases hh with h | h <;> simp [h]

private theorem odd_prod {d : ℕ} (hd : Nat.Prime d) (hle : d ≤ 19) {T : Finset ℕ} (hT : Good T) :
    ¬ d ∣ ∏ p ∈ T, p^2 := by
  intro hh
  obtain ⟨p,hp,hdp⟩ := ((Nat.prime_iff.mp hd).dvd_finsetProd_iff _).mp hh
  exact avoid (hT p hp).1 (hT p hp).2 hd.one_lt hle (hd.dvd_of_dvd_pow hdp)

private theorem v_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a*b).factorization 2 = a.factorization 2 + b.factorization 2 := by
  rw [Nat.factorization_mul ha hb]; rfl

theorem valuations {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hc : T.card + 1 = k) (hT : Good T) :
    (lhs k T).factorization 2 = k+1 ∧ (2 * nValue k T).factorization 2 = k+1 := by
  have hsn : (∏ p ∈ T, (1+p^2)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros; positivity)
  have hpn : (∏ p ∈ T, p^2) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intro p hp; exact pow_ne_zero _ (hT p hp).1.ne_zero)
  have hsk : 2 ∣ 2^k := dvd_pow_self _ (by omega)
  have hk0 : (1+2^k).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  have hs : (∏ p ∈ T, (1+p^2)).factorization 2 = T.card := by
    rw [Nat.factorization_prod_apply (by intros; positivity)]
    calc
      _ = ∑ _p ∈ T, 1 := Finset.sum_congr rfl (by intro p hp; exact (square_data (hT p hp).1 (hT p hp).2).1)
      _ = _ := by simp
  have h19 : (1+19^3 : ℕ).factorization 2 = 2 := by
    rw [show (1+19^3 : ℕ) = 2^2 * 1715 by decide, v_mul (by decide) (by decide),
      Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ 2 ∣ 1715 by decide)]
  have ha : (19^3 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
  have hb : (2 : ℕ).factorization 2 = 1 := by simpa using Nat.factorization_pow_self (n := 1) Nat.prime_two
  have hv0 := Nat.factorization_eq_zero_of_not_dvd (odd_prod Nat.prime_two (by decide) hT)
  constructor
  · unfold lhs
    rw [v_mul (by positivity) hsn, v_mul (by positivity) (by positivity), hk0, h19, hs]; omega
  · unfold nValue
    rw [v_mul (by decide) (mul_ne_zero (by positivity) hpn), v_mul (by positivity) hpn,
      v_mul (by positivity) (by positivity), Nat.factorization_pow_self Nat.prime_two, ha, hb, hv0]; omega

private theorem prod_congr_const {T : Finset ℕ} {f : ℕ → ℕ} {c : ℕ}
    (h : ∀ p ∈ T, f p ≡ c [MOD 3]) : (∏ p ∈ T, f p) ≡ c^T.card [MOD 3] := by
  induction T using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact (h a (by simp)).mul (ih (by intro p hp; exact h p (Finset.mem_insert_of_mem hp)))

theorem residues {k : ℕ} (he : Even k) {T : Finset ℕ} (hc : T.card + 1 = k) (hT : Good T) :
    lhs k T % 3 = 2 ∧ (2 * nValue k T) % 3 = 2 := by
  have hpow : 2^k ≡ 1 [MOD 3] := by
    obtain ⟨m,hm⟩ := he
    rw [show k = 2*m by omega, pow_mul]
    simpa using (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow m
  have hprod := prod_congr_const (T := T) (f := fun p => p^2) (c := 1)
    (by intro p hp; exact (square_data (hT p hp).1 (hT p hp).2).2)
  have hplus := prod_congr_const (T := T) (f := fun p => 1+p^2) (c := 2)
    (by intro p hp; exact (Nat.ModEq.refl 1).add (square_data (hT p hp).1 (hT p hp).2).2)
  simp only [one_pow] at hprod
  have hbase : (1+19^3 : ℕ) ≡ 2 [MOD 3] := by decide
  have hnbase : (19^3 : ℕ) ≡ 1 [MOD 3] := by decide
  constructor
  · change lhs k T ≡ 2 [MOD 3]
    refine ((((Nat.ModEq.refl 1).add hpow).mul hbase).mul hplus).trans ?_
    rw [show (1+1)*2*2^T.card = 2 * 2^(T.card + 1) by ring, hc]
    exact (Nat.ModEq.refl 2).mul hpow
  · change 2 * nValue k T ≡ 2 [MOD 3]
    exact (Nat.ModEq.refl 2).mul ((hpow.mul hnbase).mul hprod)

theorem five {k : ℕ} {T : Finset ℕ} (hT : Good T) : 5 ∣ lhs k T ∧ ¬ 5 ∣ 2 * nValue k T := by
  have hp : Nat.Prime 5 := by decide
  constructor
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 5 ∣ 1+19^3 by decide) _) _
  · unfold nValue
    simp only [hp.dvd_mul, show ¬5 ∣ 2 by decide, show ¬5 ∣ 19^3 by decide, odd_prod hp (by decide) hT, or_false, false_or]
    intro h; exact (show ¬5 ∣ 2 by decide) (hp.dvd_of_dvd_pow h)

theorem repeated_primes {k : ℕ} {T : Finset ℕ} (hc : T.card+1 = k) (hT : Good T) :
    (insert 19 T).card = k ∧ (∀ p ∈ insert 19 T, Nat.Prime p ∧ p^2 ∣ nValue k T) ∧
    (∃ p ∈ insert 19 T, p < 128) := by
  have hn : 19 ∉ T := by intro h; exact (Nat.lt_irrefl _) (hT 19 h).2
  refine ⟨by simpa [hn] using hc, ?_, ⟨19, by simp, by decide⟩⟩
  intro p h
  rcases Finset.mem_insert.mp h with rfl | hp
  · exact ⟨by decide, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (show 19^2 ∣ 19^3 by decide) _) _⟩
  · exact ⟨(hT p hp).1, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x : ℕ => x^2) hp) _⟩

theorem local_obstruction (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    ∃ T : Finset ℕ, T.card+1 = k ∧ Good T ∧ (insert 19 T).card = k ∧
      (∀ p ∈ insert 19 T, Nat.Prime p ∧ p^2 ∣ nValue k T) ∧ (∃ p ∈ insert 19 T, p < 128) ∧
      (lhs k T).factorization 2 = k+1 ∧ (2 * nValue k T).factorization 2 = k+1 ∧
      lhs k T % 3 = 2 ∧ (2 * nValue k T) % 3 = 2 ∧
      5 ∣ lhs k T ∧ ¬ 5 ∣ 2 * nValue k T ∧ lhs k T ≠ 2 * nValue k T := by
  obtain ⟨T, hm, hT⟩ := exists_good (k-1)
  have hc : T.card+1 = k := by omega
  obtain ⟨hc', hr, hsmall⟩ := repeated_primes hc hT
  obtain ⟨vl, vr⟩ := valuations hk hc hT
  obtain ⟨ml, mr⟩ := residues he hc hT
  obtain ⟨dl, dr⟩ := five (k := k) hT
  exact ⟨T, hc, hT, hc', hr, hsmall, vl, vr, ml, mr, dl, dr, fun h => dr (h ▸ dl)⟩

theorem factorization_formula {k : ℕ} {T : Finset ℕ} (hT : Good T) (p : ℕ) :
    (nValue k T).factorization p = (if 2 = p then k else 0) +
      (if 19 = p then 3 else 0) + (if p ∈ T then 2 else 0) := by
  let g := fun x : ℕ => x^2
  have hg : ∀ x ∈ T, g x ≠ 0 := by intro x hx; exact pow_ne_zero 2 (hT x hx).1.ne_zero
  have hgp : (T.prod g).factorization p = (if p ∈ T then 2 else 0) := by
    rw [Nat.factorization_prod_apply hg]
    calc _ = ∑ x ∈ T, (if x = p then 2 else 0) := by
           apply Finset.sum_congr rfl; intro x hx
           simp [g, (hT x hx).1.factorization_pow, Finsupp.single_apply]
         _ = _ := Finset.sum_ite_eq' T p (fun _ => 2)
  change ((2^k * 19^3) * T.prod g).factorization p = _
  rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hg), Finsupp.add_apply, hgp,
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, (show Nat.Prime 19 by decide).factorization_pow, Finsupp.single_apply, Finsupp.single_apply]

theorem prime_support {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hT : Good T) :
    (nValue k T).primeFactors = insert 2 (insert 19 T) := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_formula hT]
  simp only [Finset.mem_insert]; split_ifs <;> grind

theorem exact_repeated_set {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hT : Good T) :
    (nValue k T).primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ (nValue k T).factorization p) = insert 19 T := by
  ext p; rw [Finset.mem_filter, prime_support hk hT, factorization_formula hT]
  have hh (h : p ∈ T) := (hT p h).2
  simp only [Finset.mem_insert]; split_ifs <;> grind

theorem lhs_is_prime_power_product {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hT : Good T) :
    (∏ p ∈ (nValue k T).primeFactors, (1 + p ^ (nValue k T).factorization p)) = lhs k T := by
  have h₂ : 2 ∉ T := by intro h; have := (hT 2 h).2; omega
  have h₁₉ : 19 ∉ T := by intro h; have := (hT 19 h).2; omega
  rw [prime_support hk hT, Finset.prod_insert (by simp [h₂]), Finset.prod_insert h₁₉]
  simp only [factorization_formula hT, h₂, h₁₉]
  simp only [show (2 : ℕ) ≠ 19 by decide, show (19 : ℕ) ≠ 2 by decide, if_true, if_false, add_zero, zero_add]
  unfold lhs; rw [mul_assoc]
  congr 2
  apply Finset.prod_congr rfl; intro p hp
  have hlt := (hT p hp).2
  simp [show 2 ≠ p by omega, show 19 ≠ p by omega, hp]

private theorem value_ne_zero {k : ℕ} {T : Finset ℕ} (hT : Good T) : nValue k T ≠ 0 := by
  unfold nValue
  exact mul_ne_zero (by positivity) (Finset.prod_ne_zero_iff.mpr (by intro p hp; exact pow_ne_zero 2 (hT p hp).1.ne_zero))

theorem repeated_iff {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hT : Good T) (p : ℕ) :
    p ∈ insert 19 T ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ nValue k T := by
  rw [← exact_repeated_set hk hT, Finset.mem_filter]
  constructor
  · rintro ⟨hp, ho, he⟩
    have hp' := Nat.prime_of_mem_primeFactors hp
    exact ⟨hp', ho, (hp'.pow_dvd_iff_le_factorization (value_ne_zero hT)).mpr he⟩
  · rintro ⟨hp, ho, hd⟩
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hd, value_ne_zero hT⟩,
      ho, (hp.pow_dvd_iff_le_factorization (value_ne_zero hT)).mp hd⟩

theorem nonadmissible (T : Finset ℕ) :
    let S := insert 19 T
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097) := by
  intro S h
  have hsmall := (h.1 19 (Finset.mem_insert_self ..)).1
  omega

theorem odd_part_not_squarefree {k : ℕ} {T : Finset ℕ} (hT : Good T) :
    let n := nValue k T
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) := by
  intro n
  have h₂ : 2 ∉ T := by intro h; have := (hT 2 h).2; omega
  have he : padicValNat 2 n = k := by
    rw [← Nat.factorization_def n Nat.prime_two]
    simp [n, factorization_formula hT, h₂]
  rw [he, show n = 2^k * (19^3 * ∏ p ∈ T, p^2) by simp [n, nValue, mul_assoc],
    Nat.mul_div_cancel_left _ (by positivity)]
  intro h
  exact (Nat.squarefree_iff_prime_squarefree.mp h 19 (by decide))
    (dvd_mul_of_dvd_left (show 19*19 ∣ 19^3 by decide) _)

open OMA.R_Erdos1052_erdos_1052_R2

theorem unitary_divisor_sum {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hT : Good T) :
    let n := nValue k T
    (∑ d ∈ n.divisors with d.Coprime (n/d), d) = lhs k T :=
  (sum_udiv_eq_prod (value_ne_zero hT)).trans (lhs_is_prime_power_product hk hT)

theorem not_unitary_perfect {k : ℕ} (hk : 2 ≤ k) {T : Finset ℕ} (hT : Good T) :
    ¬ Erdos1052.IsUnitaryPerfect (nValue k T) := by
  intro h
  have hbal := (unitary_divisor_sum hk hT).symm.trans (sum_udiv_of_isUnitaryPerfect h).2
  obtain ⟨dl, dr⟩ := five (k := k) hT
  exact dr (hbal ▸ dl)

theorem original_conditions_obstruction (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    ∃ (n : ℕ) (S : Finset ℕ),
      let u := ∑ d ∈ n.divisors with d.Coprime (n / d), d
      0 < n ∧ ¬ Squarefree (n / 2 ^ padicValNat 2 n) ∧ S.card = k ∧
      (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) ∧
      ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
        ∏ z ∈ S, (((z : ℚ)+1) / ((z : ℚ)-2-(S.card : ℚ))) ≤ 2101 / 2097) ∧
      u.factorization 2 = k+1 ∧ (2*n).factorization 2 = k+1 ∧
      u % 3 = 2 ∧ (2*n) % 3 = 2 ∧ 5 ∣ u ∧ ¬ 5 ∣ 2*n ∧ ¬ Erdos1052.IsUnitaryPerfect n := by
  obtain ⟨T, _, hT, hc, _, _, vl, vr, ml, mr, dl, dr, _⟩ := local_obstruction k hk he
  refine ⟨nValue k T, insert 19 T, ?_⟩
  dsimp only
  rw [unitary_divisor_sum hk hT]
  exact ⟨Nat.pos_of_ne_zero (value_ne_zero hT), odd_part_not_squarefree hT, hc, repeated_iff hk hT,
    nonadmissible T, vl, vr, ml, mr, dl, dr, not_unitary_perfect hk hT⟩

end H3LocalObstruction
