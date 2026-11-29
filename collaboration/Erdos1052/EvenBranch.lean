import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3

/-! An exponent-independent bound for the even-valuation supplier branch of Erdős 1052. -/

namespace OMA.E1052Even
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3

theorem even_successor {q : ℕ} (hq : q % 3 = 1) (he : Even ((1+q).factorization 2)) :
    ordCompl[2] (1+q) % 3 = 2 := by
  obtain ⟨k,hk⟩ := he
  have four (n : ℕ) : (4^n : ℕ) % 3 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hpow : (2 ^ (1+q).factorization 2 : ℕ) % 3 = 1 := by
    rw [hk, ← two_mul, pow_mul]
    exact four k
  have h := congrArg (fun t : ℕ => t % 3) (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2)
  change (2^(1+q).factorization 2 * ordCompl[2] (1+q)) % 3 = (1+q) % 3 at h
  rw [Nat.mul_mod, hpow, one_mul, Nat.mod_mod] at h
  omega

theorem even_supplier_bound {a c u : ℕ} {S T : Finset ℕ} (hc : c ≠ 0)
    (hp : ∀ x ∈ S, x.Prime ∧ ¬x ∣ 2^a*c)
    (hb : u*(∏ x ∈ S, (1+x)) = 2*(2^a*c)*(∏ x ∈ S, x))
    (w : ∀ p ∈ T, ∃ q ∈ S, ordCompl[2] (1+q) ∈ S ∧ q % 3 = 1 ∧
      Even ((1+q).factorization 2) ∧ 1+p = 2*q) :
    T.card ≤ c.factorization 3 + (if 3∈S then 1 else 0) := by
  classical
  let d (x : ℕ) := ordCompl[2] (1+x)
  let f (p : ℕ) := (1+p)/2
  have hd := Finset.prod_dvd_prod_of_dvd (s:=S) d (fun x => 1+x)
    (fun x _ => Nat.ordCompl_dvd (1+x) 2)
  have hm := hd.trans (dvd_mul_left (∏ x ∈ S, (1+x)) u)
  rw [hb, show 2*(2^a*c)*(∏ x ∈ S, x) = 2^(a+1)*(c*∏ x ∈ S, x) by rw [pow_succ]; ac_rfl] at hm
  have hcop : (∏ x ∈ S, d x).Coprime 2 := Nat.coprime_prod_left_iff.mpr fun x _ =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+x≠0))).symm
  have bal := (hcop.pow_right (a+1)).dvd_of_dvd_mul_left hm
  have prime x (hx : x ∈ S) := (hp x hx).1
  have nz x (_ : x ∈ S) : d x ≠ 0 := (Nat.ordCompl_pos 2 (by omega : 1+x≠0)).ne'
  have data p (h : p ∈ T) : f p ∈ S ∧ d (f p) ∈ S ∧ 3 ∣ d (d (f p)) ∧ 1+p = 2*f p := by
    obtain ⟨q,qs,rs,hq,he,hs⟩ := w p h
    rw [show f p = q by dsimp [f]; omega]
    have hr : d q % 3 = 2 := even_successor hq he
    exact ⟨qs,rs,Nat.dvd_ordCompl_of_dvd_not_dvd (by omega : 3 ∣ 1+d q) (by decide : ¬2 ∣ 3),hs⟩
  apply le_trans _ (demand_budget hc prime nz bal Nat.prime_three)
  apply Finset.card_le_card_of_injOn (fun p => d (f p))
  · intro p h
    exact Finset.mem_filter.mpr ⟨(data p h).2.1,(data p h).2.2.1⟩
  · intro p h t ht eq
    have same := demand_inj hc prime (fun x hx hx' => (hp x hx).2 (dvd_mul_of_dvd_right hx' _))
      nz bal (data p h).1 (data t ht).1 (data p h).2.1 eq
    have := (data p h).2.2.2
    have := (data t ht).2.2.2
    omega

/-- The exact even branch in the proposed split (PR 76515, commit be5408838c42). -/
theorem proposed_even_branch :
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => a % 4 = 2 ∧ p ∣ 1 + 2 ^ a ∧ p % 384 = 253 ∧ 2557 ≤ p ∧
        ∃ q ∈ S, ordCompl[2] (1 + q) ∈ S ∧ 64 ∣ 1 + q ∧ q % 192 = 127 ∧ q % 5 ≠ 3 ∧ 1279 ≤ q ∧
          1 + p = 2 * q ∧ Even ((1 + q).factorization 2) ∧
          ordCompl[2] (1 + q) % 3 = 2)).card ≤ K := by
  intro c hc _
  refine ⟨c.factorization 3 + 1, ?_⟩
  intro a S b u _ _ _ hp hb
  apply le_trans (even_supplier_bound (a := a) (c := c) (u := u) (S := S) hc.pos.ne' hp hb ?_)
  · split_ifs <;> omega
  · intro p h
    obtain ⟨_, _, _, _, _, q, hqS, hrS, _, hq192, _, _, hpq, he, _⟩ := Finset.mem_filter.mp h
    exact ⟨q, hqS, hrS, by omega, he, hpq⟩

end OMA.E1052Even
