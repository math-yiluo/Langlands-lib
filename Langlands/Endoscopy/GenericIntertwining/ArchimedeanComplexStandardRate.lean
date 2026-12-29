import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLAnalytic
import Langlands.Representation.Archimedean.ComplexDominanceWeak

/-! # Testing complex GL standard module exponents by tempered decay -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open Langlands.LocalFactor.Archimedean MeasureTheory Filter
open ComplexGramFormula ComplexPermutation ComplexDuality ComplexPartialJacquet
  ComplexBlockLimitSum ComplexBlockLimit ComplexBlockParabolic ComplexStandardHomTransposeProof
  ComplexDominance ComplexMatrixCoefficientAnalytic
open ComplexReverseBlockRecursion (coeff)
open scoped Matrix.Norms.Operator TensorProduct _root_.Topology
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {n : ℕ} {ds : List ComplexCharacterData}

theorem diagonalRay_complex (d : Fin n → ℝ) (t : ℝ) :
    diagonalRay ℂ d t = expDiag d t := by
  apply Units.ext
  rw [diagonalRay_val, expDiag_val]
  rfl

private theorem pairing_finite (z : DualSpace n ds) :
    FiniteVectors.IsFiniteVector (complexStandardRep n ds).dual (pairing ds z) := by
  refine isFiniteVector_dual_of_equivariant (pairing ds) ?_
    ((isComplexGKModule_principalSeries n (dualChar (complexPositionCharacter ds))).1 z)
  intro k u
  refine LinearMap.ext fun h => ?_
  rw [KFiniteDual.dual_apply_apply]
  have e := integralPairing_principalSeriesRep (dualChar (complexPositionCharacter ds))
    (complexPositionCharacter ds) k u (complexStandardRep n ds k⁻¹ h)
  change pairing ds _ (complexStandardRep n ds k (complexStandardRep n ds k⁻¹ h)) = _ at e
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  exact e

private theorem coeff_neg (z : DualSpace n ds) (v : KF n ds) (d : Fin n → ℝ) (t : ℝ) :
    coeff z.val v.val (diagonalRay ℂ d (-t)) =
      ComplexMatrixCoefficientAnalytic.matrixCoefficient
        ((unitaryHaar n).map (ComplexJacquetDual.toUnitaryGroup n)) v.val
        (z.val ∘ Unitary.toUnits) (expDiag d t) := by
  rw [coeff, diagonalRay_neg, diagonalRay_complex, ← ComplexReverseRecursion.integral_mul_swap
    (ComplexStrictLanglandsQuotient.isPhasePower ds) v.2.1 z.2.1]
  exact (ComplexJacquetDual.integral_map_toUnitaryGroup
    (f := fun y => v.val (y * expDiag d t) * z.val y)
    (((continuous_of_mem_kFiniteFunctions v.2).comp (continuous_id.mul continuous_const)).mul
      (continuous_of_mem_kFiniteFunctions z.2))).symm

theorem complexStandardCoefficient_analytic (z : DualSpace n ds) (d : Fin n → ℝ) :
    IsAnalyticCoefficientFamily (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] realDiagonal ℂ n d))
      (fun v t => coeff z.val v.val (diagonalRay ℂ d (-t))) := by
  intro v t
  have he : realDiagonal ℂ n d = Matrix.diagonal (fun j => (d j : ℂ)) := rfl
  simp only [coeff_neg]
  rw [he, principalSeriesLie_one_tmul_apply_coe]
  simpa only [one_mul] using analyticAt_matrixCoefficient
    ((unitaryHaar n).map (ComplexJacquetDual.toUnitaryGroup n))
    _ (ComplexStrictLanglandsQuotient.isPhasePower ds).eq v.2
    ((continuous_of_mem_kFiniteFunctions z.2).comp continuous_unitary_toUnits) 1 d t

theorem complexStandardCoefficient_rate
    [MeasurableSpace (glComplex n).zeroGroup] [BorelSpace (glComplex n).zeroGroup]
    (μ : Measure (glComplex n).zeroGroup) [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ)}
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glComplex n) π μ)
    {b : Block ℂ n} (T : BlockEmbedding π b) (hb : b.IsIrreducibleAdmissible)
    {p : KF n ds →ₗ[ℂ] b.KFinite} (hp0 : p ≠ 0)
    (hp : IsComplexStandardIntertwining n b.gkRep b.gkLie ds p)
    (z : DualSpace n ds) (hz : ∀ v ∈ LinearMap.ker p, pairing ds z v = 0)
    (v : KF n ds) {d : Fin n → ℝ} {s : ℝ}
    (hl : HasExponentialLowerBound (fun t => coeff z.val v.val (diagonalRay ℂ d t)) s) :
    s ≤ -(2 * diagonalRho d) := by
  have hR := connectedRealPointsInnerType _ _ (glComplex n) (glComplexConnectedRealPoints n)
  have h0 (u : KF n ds) : coeff z.val u.val (diagonalRay ℂ d (-0)) = pairing ds z u := by
    rw [neg_zero, diagonalRay, generalLinearRealExp_zero]
    simp only [coeff, mul_one]
    rfl
  have h := T.tempered_quotient_rate (glComplex n) rfl (fun _ => rfl) hR
    (glComplex_maximalCompact n) hi hu hb.2 (complexStandardRep n ds) p hp.map_complexStandardRep
    (surjective_of_isComplexStandardIntertwining n hb.1 hp hp0)
    (d := d) (hp.map_complexStandardLie _) (pairing_finite z) hz (complexStandardCoefficient_analytic z d)
    h0 μ ht v (s := s) (by simpa only [neg_neg] using hl)
  simpa [Complex.finrank_real_complex] using h

section Tail
variable (a k : ℕ)

/-- Direction which dilates the last `k` coordinates. -/
def tailDirection (i : Fin (a + k)) : ℝ := if i.val < a then 0 else 1

theorem dTail_eq_diagonalRay {s : ℝ} (hs : 0 < s) :
    dTail (a := a) (k := k) (positiveUnit s hs) =
      diagonalRay ℂ (tailDirection a k) (Real.log s) := by
  apply Units.ext
  rw [dTail, GeneralLinear.Iwasawa.diagonalUnits_val, diagonalRay_val]
  congr 1
  funext i
  by_cases hi : i.val < a <;> simp [tailEntries, tailDirection, positiveUnit, hi, Real.exp_log hs]

theorem tailPower_eq_sub (e : ℕ → ℂ) :
    tailPower a k e = -(2 * diagonalRho (tailDirection a (k + 1))) -
      2 * ∑ j : Fin (k + 1), (e (a + j)).re := by
  have he (i : Fin a) : tailDirection a (k + 1) (i.castAdd (k + 1)) = 0 := by
    simp [tailDirection, i.isLt]
  have he' (i : Fin (k + 1)) : tailDirection a (k + 1) (i.natAdd a) = 1 := by
    simp [tailDirection]
  rw [diagonalRho, Fin.sum_univ_add]
  simp only [he, he', zero_mul, Finset.sum_const_zero, zero_add, one_mul, Fin.val_natAdd]
  rw [tailPower, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by simp only [normExponent, Complex.neg_re]; ring

theorem complex_tail_lower {χ : ℕ → ℂˣ → ℂ} {e : ℕ → ℂ}
    (hχ : IsPhasePower χ e) (he : ∀ l < a + k, (e (l + 1)).re ≤ (e l).re)
    (hgap : ∀ l, l + 1 = a → (e (l + 1)).re < (e l).re)
    {z v : GeneralLinear (a + (k + 1)) ℂ → ℂ}
    (hz : z ∈ principalSeries ℂ (a + (k + 1)) (dualChar χ))
    (hv : v ∈ principalSeries ℂ (a + (k + 1)) χ)
    (h0 : blockTerm (a := a) (k := k) z v ≠ 0) :
    HasExponentialLowerBound (fun t => coeff z v (diagonalRay ℂ (tailDirection a (k + 1)) t))
      (tailPower a k e) := by
  obtain ⟨c, hc, hfactor⟩ := exists_coefficient_factor (a := a) (k := k)
    complexBlockParabolicIntegration
  let ε := ‖blockTerm (a := a) (k := k) z v‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr h0)
  have hlim := tendsto_tripleΦ_of_gap (a := a) (k := k) complexBlockChartIntegrable hχ he hgap hz hv
  have hm : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine ⟨fun m => Real.log ((m : ℝ) + 1), Real.tendsto_log_atTop.comp hm, c * ε,
    mul_pos hc hε, ?_⟩
  filter_upwards [hlim.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr h0)))]
    with m hm'
  have hs : 0 < (m : ℝ) + 1 := by positivity
  rw [← dTail_eq_diagonalRay a (k + 1) hs, hfactor hχ hz hv hs, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hc.le, norm_tailScalar hχ hs, Real.rpow_def_of_pos hs,
    mul_comm (Real.log _), mul_assoc, mul_comm ε]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm'.le (Real.exp_pos _).le) hc.le

/-- The real exponents in the final block at a strict drop have
nonnegative sum for a tempered quotient. -/
theorem complex_tempered_tail_nonneg
    (he : ∀ l < a + k, (complexPositionExponent ds (l + 1)).re ≤ (complexPositionExponent ds l).re)
    (hgap : ∀ l, l + 1 = a →
      (complexPositionExponent ds (l + 1)).re < (complexPositionExponent ds l).re)
    [MeasurableSpace (glComplex (a + (k + 1))).zeroGroup]
    [BorelSpace (glComplex (a + (k + 1))).zeroGroup]
    (μ : Measure (glComplex (a + (k + 1))).zeroGroup) [μ.IsHaarMeasure]
    {π : HilbertRepresentation.{0,w} (GeneralLinear (a + (k + 1)) ℂ)}
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glComplex (a + (k + 1))) π μ)
    {b : Block ℂ (a + (k + 1))} (T : BlockEmbedding π b) (hb : b.IsIrreducibleAdmissible)
    {p : KF (a + (k + 1)) ds →ₗ[ℂ] b.KFinite} (hp0 : p ≠ 0)
    (hp : IsComplexStandardIntertwining _ b.gkRep b.gkLie ds p) :
    0 ≤ ∑ j : Fin (k + 1), (complexPositionExponent ds (a + j)).re := by
  have hker := ker_stable hp
  let P := functionSubspace (LinearMap.ker p)
  let χ := complexPositionCharacter ds
  let U := ComplexJacquetKernel.annihilator χ P (functionSubspace_le (LinearMap.ker p))
  have hUK := ComplexJacquetKernel.annihilator_rightTranslation P
    (functionSubspace_le (LinearMap.ker p)) (functionSubspace_rightTranslation hker)
  have hU0 : U ≠ ⊥ := annihilator_functionSubspace_ne_bot hker (ker_ne_top hp0)
  obtain ⟨z, hz, hz1⟩ := exists_mem_apply_one_ne_zero
    (ComplexJacquetKernel.annihilator_le P (functionSubspace_le (LinearMap.ker p))) hUK hU0
  let u : DualSpace (a + (k + 1)) ds := ⟨z, hz.1⟩
  have hAnn : ∀ x ∈ LinearMap.ker p, pairing ds u x = 0 := fun x hx =>
    hz.2 x.val ⟨x, hx, rfl⟩
  have hχ := ComplexStrictLanglandsQuotient.isPhasePower ds
  obtain ⟨x, hx, hx0⟩ := exists_blockTerm_ne_zero (a := a) (k := k) (u := z) hχ he hz.1 hz1
  have hl := complex_tail_lower a k hχ he hgap hz.1.1 hx.1 hx0
  have h := complexStandardCoefficient_rate μ hi hu ht T hb hp0 hp u hAnn ⟨x, hx⟩ hl
  rw [tailPower_eq_sub] at h
  linarith only [h]

end Tail

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
