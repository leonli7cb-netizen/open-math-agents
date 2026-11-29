import OMAReductions.R_Erdos1052_erdos_1052_R2
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
酉完全数的专用 LTE 和式已见 `Erdos1052.erdos_1052.R4.H1.R3.H2.R1.lean`
（@bennybuoy，`valuation_sum`）。本文件给出一般有限乘积版本，进而导出两类
额外贡献可叠加的计数界，以及三进赋值等于一的充要分类。
-/

namespace H3ThreeAdic

/-- `3` divides the factor exactly at residue two and an odd exponent. -/
theorem three_dvd_factor_iff (p k : ℕ) : 3 ∣ 1 + p ^ k ↔ p % 3 = 2 ∧ Odd k := by
  constructor
  · intro h
    have hmod : p ^ k % 3 = 2 := by omega
    constructor
    · by_contra hne
      have hres : p % 3 = 0 ∨ p % 3 = 1 := by omega
      rw [Nat.pow_mod] at hmod
      rcases hres with hz | ho
      · cases k <;> simp [hz] at hmod
      · simp [ho] at hmod
    · by_contra hnot
      obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp hnot
      rw [hj, pow_add, Nat.mul_mod] at hmod
      have hres : p ^ j % 3 = 0 ∨ p ^ j % 3 = 1 ∨ p ^ j % 3 = 2 := by omega
      rcases hres with h | h | h <;> simp [h] at hmod
  · rintro ⟨hp, ⟨j, rfl⟩⟩
    have hsq : (p ^ 2) % 3 = 1 := by rw [Nat.pow_mod, hp]
    have hpow : p ^ (2 * j + 1) % 3 = 2 := by
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod (p ^ 2), hsq, hp]; simp
    omega

/-- Exact local contribution to the three-adic budget (no primality assumption on `p`). -/
theorem factor_value (p k : ℕ) : padicValNat 3 (1 + p ^ k) =
    if p % 3 = 2 ∧ Odd k then padicValNat 3 (p + 1) + padicValNat 3 k else 0 := by
  split_ifs with h
  · obtain ⟨hp, hk⟩ := h
    simpa [add_comm] using (padicValNat.pow_add_pow (p := 3) (x := p) (y := 1)
      (by decide) (by omega) (by omega) hk)
  · exact padicValNat.eq_zero_of_not_dvd (fun hd => h ((three_dvd_factor_iff p k).mp hd))

private theorem product_value (P : Finset ℕ) (e : ℕ → ℕ) :
    padicValNat 3 (∏ p ∈ P, (1 + p ^ e p)) = ∑ p ∈ P, padicValNat 3 (1 + p ^ e p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp, padicValNat.mul (by omega)
      (Finset.prod_ne_zero_iff.mpr (by intro q hq; omega)), ih]

/-- The full budget extracted from a unitary-divisor product equation. -/
theorem budget (P : Finset ℕ) (e : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ p ∈ P, (1 + p ^ e p)) = 2 * n) :
    padicValNat 3 n = ∑ p ∈ P with p % 3 = 2 ∧ Odd (e p),
      (padicValNat 3 (p + 1) + padicValNat 3 (e p)) := by
  have h := product_value P e
  rw [hprod, padicValNat.mul (by decide) hn, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2),
    zero_add] at h
  rw [h, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun p _ => factor_value p (e p))

/-- Every selected index costs one unit, plus one unit for each of the two obstructions.
If both obstructions occur at an index, both extra units are charged. -/
theorem charged_card_le (P : Finset ℕ) (e : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ p ∈ P, (1 + p ^ e p)) = 2 * n) :
    let S := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
    S.card + (S.filter (fun p => p % 9 = 8)).card + (S.filter (fun p => 3 ∣ e p)).card ≤
      padicValNat 3 n := by
  intro S
  rw [budget P e hn hprod]
  change _ ≤ ∑ p ∈ S, (padicValNat 3 (p + 1) + padicValNat 3 (e p))
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨hr, ho⟩ := (Finset.mem_filter.mp hp).2
  have hpos := ho.pos.ne'
  have h1 : 1 ≤ padicValNat 3 (p + 1) := (padicValNat_dvd_iff_le (by omega)).mp (by simpa using (by omega : 3 ∣ p + 1))
  have h2 (h : p % 9 = 8) : 2 ≤ padicValNat 3 (p + 1) := (padicValNat_dvd_iff_le (by omega)).mp (by change 9 ∣ p + 1; omega)
  have he (h : 3 ∣ e p) : 1 ≤ padicValNat 3 (e p) := (padicValNat_dvd_iff_le hpos).mp (by simpa using h)
  split_ifs <;> omega

/-- 预算恰为一，当且仅当恰有一个贡献者，且两种额外贡献都不出现。 -/
theorem budget_one_iff (P : Finset ℕ) (e : ℕ → ℕ) {n : ℕ} (hn : n ≠ 0)
    (hprod : (∏ p ∈ P, (1 + p ^ e p)) = 2 * n) :
    let S := P.filter (fun p => p % 3 = 2 ∧ Odd (e p))
    padicValNat 3 n = 1 ↔ ∃ p, S = {p} ∧ p % 9 ≠ 8 ∧ ¬3 ∣ e p := by
  intro S
  have b := budget P e hn hprod
  change padicValNat 3 n = ∑ p ∈ S, _ at b
  have c := charged_card_le P e hn hprod
  change S.card + (S.filter _).card + (S.filter _).card ≤ padicValNat 3 n at c
  constructor
  · intro h
    have hne : S.Nonempty := by
      by_contra he
      rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at b
      omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (show S.card = 1 by have := hne.card_pos; omega)
    refine ⟨p, hp, ?_, ?_⟩
    · intro bad
      have hm : p ∈ S.filter (fun q => q % 9 = 8) := by simp [hp, bad]
      have := Finset.card_pos.mpr ⟨p, hm⟩
      have := hne.card_pos
      omega
    · intro bad
      have hm : p ∈ S.filter (fun q => 3 ∣ e q) := by simp [hp, bad]
      have := Finset.card_pos.mpr ⟨p, hm⟩
      have := hne.card_pos
      omega
  · rintro ⟨p, hp, hnine, he⟩
    have hmem : p ∈ S := by simp [hp]
    have hres := (Finset.mem_filter.mp hmem).2.1
    have hlow : 1 ≤ padicValNat 3 (p+1) := (padicValNat_dvd_iff_le (by omega)).mp (by simpa using (by omega : 3 ∣ p+1))
    have hhigh : ¬ 2 ≤ padicValNat 3 (p+1) := by
      intro hh
      have hd := (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mpr hh
      change 9 ∣ p+1 at hd
      omega
    rw [hp, Finset.sum_singleton, padicValNat.eq_zero_of_not_dvd he] at b
    omega

open OMA.R_Erdos1052_erdos_1052_R2

private theorem unitary_product {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)) = 2 * n :=
  (sum_udiv_eq_prod h.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect h).2

/-- 已有专用和式的命名入口；先例见文件头。 -/
theorem unitary_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    padicValNat 3 n = ∑ p ∈ n.primeFactors with p % 3 = 2 ∧ Odd (n.factorization p),
      (padicValNat 3 (p + 1) + padicValNat 3 (n.factorization p)) :=
  budget n.primeFactors n.factorization h.2.ne' (unitary_product h)

/-- 对酉完全数，两种额外贡献可在同一素数上叠加。 -/
theorem unitary_charged_card_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    S.card + (S.filter (fun p => p % 9 = 8)).card +
      (S.filter (fun p => 3 ∣ n.factorization p)).card ≤ padicValNat 3 n :=
  charged_card_le n.primeFactors n.factorization h.2.ne' (unitary_product h)

/-- 对酉完全数，三进赋值等于一的充要结构。 -/
theorem unitary_budget_one_iff {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))
    padicValNat 3 n = 1 ↔ ∃ p, S = {p} ∧ p % 9 ≠ 8 ∧ ¬3 ∣ n.factorization p :=
  budget_one_iff n.primeFactors n.factorization h.2.ne' (unitary_product h)

end H3ThreeAdic
