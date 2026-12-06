import Langlands.Global.Factors.CyclicBaseChangeTwistSumPairLogLimitProof
import Langlands.Representation.RankinSelberg.UnitarySupportPairGammaOrder

/-! # The pair Euler polynomial from the local gamma orders -/

noncomputable section

set_option autoImplicit false

universe uι

namespace Langlands.BaseChange

open LocalFactor Polynomial RankinSelberg

private theorem exists_spectralPoint_of_ne_zero {q : ℕ} (hq : 1 < q)
    {x : ℂ} (hx : x ≠ 0) : ∃ s : ℂ, spectralPoint q s = x := by
  have hqR : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog : (Real.log (q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos hqR).ne'
  refine ⟨-Complex.log x / (Real.log (q : ℝ) : ℂ), ?_⟩
  rw [spectralPoint_eq_spectralParameter q (zero_lt_one.trans hqR)]
  have he : -(-Complex.log x / (Real.log (q : ℝ) : ℂ)) *
      (Real.log (q : ℝ) : ℂ) = Complex.log x := by field_simp
  change Complex.exp (-(-Complex.log x / (Real.log (q : ℝ) : ℂ)) *
    (Real.log (q : ℝ) : ℂ)) = x
  rw [he, Complex.exp_log hx]

private theorem eq_of_normalized_rootMultiplicities {P Q : ℂ[X]}
    (hP : P.coeff 0 = 1) (hQ : Q.coeff 0 = 1)
    (h : ∀ x : ℂ, P.rootMultiplicity x = Q.rootMultiplicity x) : P = Q := by
  classical
  have hroots : P.roots = Q.roots := Multiset.ext.mpr fun x => by
    simpa only [count_roots] using h x
  have hsplitP : P.Splits := IsAlgClosed.splits P
  have hsplitQ : Q.Splits := IsAlgClosed.splits Q
  have heP := hsplitP.eval_eq_prod_roots 0
  have heQ := hsplitQ.eval_eq_prod_roots 0
  rw [← coeff_zero_eq_eval_zero, hP, hroots] at heP
  rw [← coeff_zero_eq_eval_zero, hQ] at heQ
  have hn : (Q.roots.map ((0 : ℂ) - ·)).prod ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heQ
    exact one_ne_zero heQ
  have hl := mul_right_cancel₀ hn (heP.symm.trans heQ)
  rw [hsplitP.eq_prod_roots, hsplitQ.eq_prod_roots, hroots, hl]

/-- For normalized forward Euler polynomials, gamma order comparison gives
the residue-degree product identity if the forward and dual polynomials
have no roots in the open unit disk. -/
def CyclicInductionPairEulerFromGammaOrderStatement : Prop :=
  ∀ {ι : Type uι} (S : Finset ι) {qF qE f : ℕ}, 1 < qF → 1 < qE → qE = qF ^ f →
    ∀ (δF δE : ℂˣ), (δF : ℂ) = (qF : ℂ)⁻¹ → (δE : ℂ) = (qE : ℂ)⁻¹ →
      ∀ (cF : ℂˣ) (mF : ℤ) (cE : ι → ℂˣ) (mE : ι → ℤ) (P Pd : ℂ[X]) (Q Qd : ι → ℂ[X]),
        P.coeff 0 = 1 → (∀ i ∈ S, (Q i).coeff 0 = 1) →
        (∀ x : ℂ, ‖x‖ < 1 → P.eval x ≠ 0) →
        (∀ x : ℂ, ‖x‖ < 1 → Pd.eval x ≠ 0) →
        (∀ i ∈ S, ∀ x : ℂ, ‖x‖ < 1 → (Q i).eval x ≠ 0) →
        (∀ i ∈ S, ∀ x : ℂ, ‖x‖ < 1 → (Qd i).eval x ≠ 0) →
        (∀ s : ℂ,
          meromorphicOrderAt (rationalSpectralValue qF (rationalGammaExpression δF cF mF P Pd)) s =
            ∑ i ∈ S, meromorphicOrderAt
              (rationalSpectralValue qE (rationalGammaExpression δE (cE i) (mE i) (Q i) (Qd i))) s) →
        P = ∏ i ∈ S, (Q i).comp (X ^ f)

theorem cyclicInductionPairEulerFromGammaOrder :
    CyclicInductionPairEulerFromGammaOrderStatement.{uι} := by
  intro ι S qF qE f hqF hqE hpow δF δE hδF hδE cF mF cE mE P Pd Q Qd
    hP hQ hPdisk hPddisk hQdisk hQddisk horder
  have hf : 0 < f := by
    by_contra! h
    have hf0 : f = 0 := by omega
    simp [hpow, hf0] at hqE
  have hpoint (s : ℂ) : spectralPoint qE s = spectralPoint qF s ^ f :=
    hpow ▸ Global.SpectralPairLog.spectralPoint_pow qF f (by omega) s
  have hpowDisk {x : ℂ} (hx : ‖x‖ < 1) : ‖x ^ f‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hx hf.ne'
  have hP0 : P ≠ 0 := by
    intro h
    simp [h] at hP
  have hPd0 : Pd ≠ 0 := by
    intro h
    exact hPddisk 0 (by simp) (by simp [h])
  have hQ0 (i : ι) (hi : i ∈ S) : Q i ≠ 0 := by
    intro h
    simpa [h] using hQ i hi
  have hQd0 (i : ι) (hi : i ∈ S) : Qd i ≠ 0 := by
    intro h
    exact hQddisk i hi 0 (by simp) (by simp [h])
  have hcomp (i : ι) (hi : i ∈ S) : ((Q i).comp (X ^ f)).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X, zero_pow hf.ne',
      ← coeff_zero_eq_eval_zero, hQ i hi]
  have hcomp0 (i : ι) (hi : i ∈ S) : (Q i).comp (X ^ f) ≠ 0 := by
    intro h
    simpa [h] using hcomp i hi
  apply eq_of_normalized_rootMultiplicities hP
  · rw [coeff_zero_eq_eval_zero]
    change (evalRingHom 0) (∏ i ∈ S, (Q i).comp (X ^ f)) = 1
    rw [map_prod]
    exact Finset.prod_eq_one fun i hi => (coeff_zero_eq_eval_zero _).symm.trans (hcomp i hi)
  intro x
  rw [rootMultiplicity_finsetProd S _ hcomp0]
  by_cases hx : ‖x‖ < 1
  · rw [rootMultiplicity_eq_zero (hPdisk x hx)]
    symm
    exact Finset.sum_eq_zero fun i hi => rootMultiplicity_eq_zero (by
      simpa only [IsRoot, eval_comp, eval_pow, eval_X] using hQdisk i hi (x ^ f) (hpowDisk hx))
  have hx1 : 1 ≤ ‖x‖ := le_of_not_gt hx
  have hx0 : x ≠ 0 := by
    intro h
    exact (not_le_of_gt (show (0 : ℝ) < 1 by norm_num)) (by simpa [h] using hx1)
  obtain ⟨s, hs⟩ := exists_spectralPoint_of_ne_zero hqF hx0
  have hreflect : ‖spectralPoint qF (1 - s)‖ < 1 := by
    rw [spectralPoint_one_sub hqF, hs, norm_div, norm_inv, Complex.norm_natCast,
      div_lt_one (zero_lt_one.trans_le hx1)]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast hqF)).trans_le hx1
  have hreflectE : ‖spectralPoint qE (1 - s)‖ < 1 := by
    rw [hpoint]
    exact hpowDisk hreflect
  have hupper (i : ι) (hi : i ∈ S) :
      meromorphicOrderAt
          (rationalSpectralValue qE (rationalGammaExpression δE (cE i) (mE i) (Q i) (Qd i))) s =
        (((((Q i).comp (X ^ f)).rootMultiplicity x : ℕ) : ℤ) : WithTop ℤ) := by
    have heval :
        (fun z : ℂ => ((Q i).comp (X ^ f)).eval (spectralPoint qF z)) =
          fun z : ℂ => (Q i).eval (spectralPoint qE z) := by
      funext z
      rw [eval_comp, eval_pow, eval_X, hpoint]
    have hmult := meromorphicOrderAt_eval_spectralPoint qF hqF _ (hcomp0 i hi) s
    rw [heval, meromorphicOrderAt_eval_spectralPoint qE hqE _ (hQ0 i hi), hs] at hmult
    rw [meromorphicOrderAt_rationalGammaExpression qE hqE δE (cE i) hδE (mE i)
      (Q i) (Qd i) (hQ0 i hi) (hQd0 i hi) s,
      rootMultiplicity_eq_zero (hQddisk i hi _ hreflectE), Nat.cast_zero, sub_zero, hmult]
  have ho := horder s
  rw [meromorphicOrderAt_rationalGammaExpression qF hqF δF cF hδF mF P Pd hP0 hPd0 s,
    rootMultiplicity_eq_zero (hPddisk _ hreflect), Nat.cast_zero, sub_zero, hs,
    Finset.sum_congr rfl hupper, ← WithTop.coe_sum, ← Nat.cast_sum] at ho
  exact_mod_cast ho

end Langlands.BaseChange
