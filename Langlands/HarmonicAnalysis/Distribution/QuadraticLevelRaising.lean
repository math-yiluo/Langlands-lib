import Langlands.HarmonicAnalysis.Distribution.QuadraticLevelCutoff
import Langlands.HarmonicAnalysis.Distribution.QuadraticDistributionActions

/-! # The projected quadratic level as a raising operator -/

noncomputable section

open Module MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions
open Langlands.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

attribute [local instance] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (B : LinearMap.BilinForm ℝ E) (P : E →L[ℝ] E)
  (hP : ∀ x y, B (P x) y = B (P y) x) (hPP : ∀ x, P (P x) = P x)

local notation "Q" => projectedQuadraticLevel B P
local notation "hQ" => contDiff_projectedQuadraticLevel B P
local notation "M" => localScalarMultiplierCLM (Ω := Ω) (ContDiff.contDiffOn hQ)
local notation "V[" A "]" => vectorFieldDivergenceTest (Ω := Ω) (ContDiff.contDiffOn (ContinuousLinearMap.contDiff A))
local notation "T" => linearFieldDistributionAction (Ω := Ω) P
local notation "a" => (LinearMap.trace ℝ E P.toLinearMap / 2 : ℝ)

/-- The transpose of multiplication by minus a quarter of the projected quadratic level. -/
def quadraticLevelRaising : End ℂ (𝓓'(Ω, ℂ)) :=
  distributionTestAction ((-1 / 4 : ℝ) • M)

local notation "R" => quadraticLevelRaising (Ω := Ω) B P

theorem isVanishingOn_quadraticLevelRaising {D : 𝓓'(Ω, ℂ)} {s : Set E}
    (hD : Distribution.IsVanishingOn D s) : Distribution.IsVanishingOn (R D) s := by
  apply isVanishingOn_distributionTestAction _ _ hD
  intro f
  apply closure_minimal _ isClosed_closure
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change (-1 / 4 : ℝ) • (M f x) = 0
  change f x = 0 at hz
  rw [localScalarMultiplierCLM_apply, hz, zero_mul, smul_zero]

include hP in
private theorem field_level (X : E →L[ℝ] E) (f : 𝓓(Ω, ℝ)) (x : E) :
    M (V[X] f) x - V[X] (M f) x = 2 * f x * B (P x) (X x) := by
  have hcoe : (M f : E → ℝ) = fun y => f y * Q y := funext (localScalarMultiplierCLM_apply _ f)
  have hmul := ((f.contDiff.differentiable (by simp) x).hasFDerivAt.mul
    (((hQ).differentiable (by simp) x).hasFDerivAt)).fderiv
  change fderiv ℝ (fun y => f y * Q y) x = _ at hmul
  rw [localScalarMultiplierCLM_apply, vectorFieldDivergenceTest_apply,
    vectorFieldDivergenceTest_apply, localScalarMultiplierCLM_apply, hcoe, hmul]
  simp only [add_apply, smul_apply, smul_eq_mul, fderiv_projectedQuadraticLevel B P hP]
  ring

include hP in
theorem commute_quadraticLevelRaising_field (X : E →L[ℝ] E)
    (hX : ∀ x, B (P x) (X x) = 0) : Commute R (linearFieldDistributionAction X) := by
  have he : Commute M V[X] := by
    apply ContinuousLinearMap.ext
    intro f
    ext x
    exact sub_eq_zero.mp ((field_level B P hP X f x).trans (by rw [hX, mul_zero]))
  ext D f
  change D (V[X] ((-1 / 4 : ℝ) • M f)) = D ((-1 / 4 : ℝ) • M (V[X] f))
  rw [map_smul (V[X]), show V[X] (M f) = M (V[X] f) from DFunLike.congr_fun he.eq.symm f]

include hP hPP in
theorem shiftedEuler_lie_quadraticLevelRaising : ⁅T + a • 1, R⁆ = 2 • R := by
  have he : ⁅M, V[P]⁆ = 2 • M := by
    apply ContinuousLinearMap.ext
    intro f
    ext x
    change M (V[P] f) x - V[P] (M f) x = 2 • M f x
    rw [field_level B P hP, hP x (P x), hPP, localScalarMultiplierCLM_apply, two_smul]
    unfold projectedQuadraticLevel
    ring
  rw [add_lie, smul_lie, show ⁅(1 : End ℂ (𝓓'(Ω, ℂ))), R⁆ = 0 by
    rw [Ring.lie_def, one_mul, mul_one, sub_self], smul_zero, add_zero]
  change ⁅distributionTestAction V[P], distributionTestAction ((-1 / 4 : ℝ) • M)⁆ = _
  rw [← distributionTestAction_lie, smul_lie, he, two_smul, smul_add, map_add, two_smul]
  rfl

include hP hPP in
theorem quadraticLevelRaising_lie_laplacian (hB : B.Nondegenerate) (hs : B.IsSymm)
    (b : Basis ι ℝ E) : ⁅R, bilinFormLaplacianDistributionAction B hB b⁆ = T + a • 1 := by
  let L := bilinFormLaplacianTestCLM (Ω := Ω) B hB b
  have he : ⁅L, (-1 / 4 : ℝ) • M⁆ = V[P] + a • 1 := by
    rw [lie_smul]
    apply ContinuousLinearMap.ext
    intro f
    ext x
    change (-1 / 4 : ℝ) • (L (M f) x - M (L f) x) = V[P] f x + a • f x
    have hl := bilinFormLaplacianTestCLM_projectedQuadraticLevel B P hP hPP hB hs b
      (θ := id) contDiff_id f x
    change L (M f) x = _ at hl
    rw [hl, localScalarMultiplierCLM_apply, vectorFieldDivergenceTest_apply,
      vectorFieldDivergence_linear]
    have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := funext deriv_id
    simp only [id_eq, hd, deriv_const, smul_eq_mul]
    unfold L
    ring
  change ⁅distributionTestAction ((-1 / 4 : ℝ) • M), distributionTestAction L⁆ = _
  rw [← distributionTestAction_lie, he, map_add, map_smul, distributionTestAction_one]
  rfl

/-- The commutator with the full Laplacian determines the commutator with its
weight minus two part if the complementary part commutes with the shifted Euler action. -/
theorem lie_lowering_of_lie_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    (H J F C : End ℂ V) (hsum : ⁅J, F + C⁆ = H) (hJ : ⁅H, J⁆ = 2 • J)
    (hF : ⁅H, F⁆ = -(2 • F)) (hC : Commute H C) : ⁅J, F⁆ = H := by
  have hh : ⁅H, ⁅J, F + C⁆⁆ = 0 := by rw [hsum, lie_self]
  rw [leibniz_lie, hJ, two_smul, add_lie, hsum, lie_add H F C, hF,
    show ⁅H, C⁆ = 0 from sub_eq_zero.mpr hC.eq, add_zero, lie_neg, two_smul, lie_add] at hh
  have h : (2 : ℂ) • ⁅J, F⁆ = (2 : ℂ) • H := by
    rw [two_smul ℂ, two_smul ℂ]
    exact (sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact hh)).symm
  exact smul_right_injective (End ℂ V) (by norm_num : (2 : ℂ) ≠ 0) h

include hP hPP in
theorem quadraticLevelRaising_laplacian_defect_eq_zero [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {v : E → ℂ} (hB : B.Nondegenerate) (hs : B.IsSymm) (b : Basis ι ℝ E)
    (hi : LocallyIntegrableOn v Ω μ) (ha : ∀ᵐ x ∂μ, Q x ≠ 0) (z : ℂ) :
    let S := Distribution.ofFun Ω v μ ⊤
    let D := bilinFormLaplacianDistributionAction B hB b S - z • S
    Distribution.IsVanishingOn D {x | Q x ≠ 0} → R D = 0 := by
  intro S D hvan
  apply DFunLike.ext
  intro f
  change D ((-1 / 4 : ℝ) • M f) = 0
  rw [map_smul, show D (M f) = 0 from
    quadraticLevel_mul_laplacian_defect_eq_zero B P hP hPP hB hs b hi ha z hvan f, smul_zero]

end Langlands.HarmonicAnalysis
