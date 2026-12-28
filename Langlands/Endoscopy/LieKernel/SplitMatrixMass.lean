import Langlands.Endoscopy.LieKernel.SplitMatrixCartan

/-! # Absolute integrability and nonvanishing on the split Cartan -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.SplitMatrix

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] locallyOfFiniteType_G2 measurableSpaceF borelSpaceF secondCountableF
  lam_isAddHaarMeasure t2Space_F isModuleTopology_space t2Space_points locallyCompactSpace_points

variable {ψ : UnitaryAdditiveCharacter F} (P : Kernel (G2 F) ψ)

/-- On the diagonal the phased orbital integral is absolutely integrable. -/
theorem integrable_phase_J (hP : P.IsKernel) (a b : F) (f : SchwartzBruhat (Space (G2 F))) :
    Integrable (fun t : F × F => ψ.complex (a * t.1 + b * t.2) * P.J (diagPt t.1 t.2) f)
      ((lam ψ).prod (lam ψ)) := by
  have := P.dg.2
  obtain ⟨dt, hdt⟩ := exists_torusMeasure P hP.coherent
  have hΦ := integrable_phiFun P.dg.val ψ a b f.val f.2.1.continuous f.2.2
  refine (hΦ.integral_prod_left.integral_prod_left.const_mul (iwasawaConst ψ dt)).congr ?_
  filter_upwards [ae_ne_diag ψ] with t ht
  rw [J_diag P dt hdt ht f]
  simp only [phiFun, integral_const_mul]
  ring

theorem integrable_J (hP : P.IsKernel) (f : SchwartzBruhat (Space (G2 F))) :
    Integrable (fun t : F × F => P.J (diagPt t.1 t.2) f) ((lam ψ).prod (lam ψ)) := by
  simpa only [zero_mul, zero_add, AddChar.map_zero_eq_one, one_mul] using
    integrable_phase_J P hP 0 0 f

/-- Nonvanishing requires an orbit meeting the nonzero locus of the test. -/
theorem J_ne_zero {f : SchwartzBruhat (Space (G2 F))} {y : Space (G2 F)} (h : P.J y f ≠ 0) :
    Regular (G2 F) y ∧ ∃ g : rationalPoints (G2 F), f.val (g • y) ≠ 0 := by
  unfold Kernel.J at h
  split at h
  next hy =>
    refine ⟨hy, ?_⟩
    by_contra! hn
    have hz : ActionOrbital.orbitFunction (rationalPoints (G2 F)) y f.val = 0 := by
      funext q
      induction q using Quotient.inductionOn with | h g => exact hn g⁻¹
    simp [ActionOrbital.orbitalIntegral, hz] at h
  next => exact (h rfl).elim

/-- Nonnegative real-valued tests give nonnegative real-valued orbital integrals. -/
theorem J_ofReal_norm {f : SchwartzBruhat (Space (G2 F))}
    (hf : ∀ y, f.val y = (‖f.val y‖ : ℂ)) (y : Space (G2 F)) :
    P.J y f = (‖P.J y f‖ : ℂ) := by
  unfold Kernel.J
  split
  next hy =>
    let H := ActionOrbital.orbitFunction (rationalPoints (G2 F)) y f.val
    let m := (P.measures y hy).ν
    have hH : ∀ q, H q = (‖H q‖ : ℂ) := by
      intro q
      induction q using Quotient.inductionOn with | h g => exact hf (g⁻¹ • y)
    have he : ActionOrbital.orbitalIntegral (rationalPoints (G2 F)) y m f.val =
        ((∫ q, ‖H q‖ ∂m : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Eventually.of_forall hH)
    have hp : 0 ≤ ∫ q, ‖H q‖ ∂m := integral_nonneg fun _ => norm_nonneg _
    have hd : 0 ≤ lieDiscriminantFactor F y := Real.sqrt_nonneg _
    rw [he, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hd, abs_of_nonneg hp, Complex.ofReal_mul]
  next => simp

variable [CharZero F]

/-- The unweighted diagonal integral is nonzero if the ordinary Weyl formula detects the
nonnegative test on this Cartan alone. -/
theorem integral_J_ne_zero (hP : P.IsKernel)
    (ht : ∀ X Y, P.pairing.form (coord X) (coord Y) = Matrix.trace (X * Y))
    {c d : F} (hcd : c ≠ d) {C : Cartans (G2 F)} {j : Fin C.n} (hj : C.point j = diagPt c d)
    (f : SchwartzBruhat (Space (G2 F))) (hf : ∀ y, f.val y = (‖f.val y‖ : ℂ))
    (hI : (∫ y, f.val y ∂P.dx) ≠ 0)
    (hs : ∀ y, P.J y f ≠ 0 → Regular (G2 F) y ∧ ∃ g, SendsTorus (G2 F) (diagPt c d) y g) :
    (∫ t : F × F, P.J (diagPt t.1 t.2) f ∂((lam ψ).prod (lam ψ))) ≠ 0 := by
  intro hzero
  obtain ⟨N⟩ := hP.normalization
  have hw := weylSum_diag P ht hcd hj (fun y h => hs y (right_ne_zero_of_mul h))
    (hP.integration N C f)
  have hn : (∫ t : F × F, ‖P.J (diagPt t.1 t.2) f‖ ∂((lam ψ).prod (lam ψ))) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    rw [← integral_complex_ofReal, ← hzero]
    exact integral_congr_ae (Eventually.of_forall fun t => (J_ofReal_norm P hf _).symm)
  have hae := (integral_eq_zero_iff_of_nonneg (fun t => norm_nonneg _)
    (integrable_J P hP f).norm).mp hn
  apply hI
  rw [hw]
  suffices (∫ t : F × F,
      (↑(N.b (diagPt t.1 t.2) / N.a * lieDiscriminantFactor F (diagPt t.1 t.2)) : ℂ) *
        P.J (diagPt t.1 t.2) f ∂((lam ψ).prod (lam ψ))) = 0 by rw [this, mul_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [hae] with t ht'
  have hJ : P.J (diagPt t.1 t.2) f = 0 := norm_eq_zero.mp ht'
  rw [hJ, mul_zero]
  rfl

end Langlands.Endoscopy.LieKernel.SplitMatrix
