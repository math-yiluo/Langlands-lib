import Langlands.Analysis.OneParameterExponential
import Langlands.Geometry.Manifold.BoundarylessOneParameterSubgroup
import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Representation.Archimedean.HarishChandraRegularComponents

/-! # Real adjoint exponentials and the regular locus -/

noncomputable section

open MeasureTheory Set
open Langlands.Analysis.OneParameter Langlands.Geometry.Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔅" => Module.Basis.baseChange ℂ (Module.finBasis ℝ 𝔤)
local notation "Mat" => Matrix (Fin (Module.finrank ℝ 𝔤)) (Fin (Module.finrank ℝ 𝔤)) ℂ

/-- Scalar extension followed by matrix coordinates in the complex adjoint basis,
as a continuous real linear map on tangent endomorphisms. -/
def complexAdjointMatrixLinear : (E →L[ℝ] E) →L[ℝ] Mat :=
  let forget : (E →L[ℝ] E) →ₗ[ℝ] Module.End ℝ 𝔤 :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  (((LinearMap.toMatrixAlgEquiv 𝔅).toLinearMap.restrictScalars ℝ).comp
    ((Module.End.baseChangeHom ℝ ℂ 𝔤).toLinearMap.comp forget)).toContinuousLinearMap

private theorem complexAdjointMatrixLinear_apply_adjoint (X : 𝔤) :
    complexAdjointMatrixLinear (G := G) I (continuousLieAdjoint (G := G) I X) =
      complexAdjointLieMatrix I ((1 : ℂ) ⊗ₜ[ℝ] X) := by
  let L : Module.End ℝ 𝔤 := (continuousLieAdjoint (G := G) I X).toLinearMap
  have hL : L = LieAlgebra.ad ℝ 𝔤 X :=
    LinearMap.ext (continuousLieAdjoint_apply I X)
  change LinearMap.toMatrix 𝔅 𝔅 (L.baseChange ℂ) =
    LinearMap.toMatrix 𝔅 𝔅 (LieAlgebra.ad ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] X))
  rw [hL]
  congr 1
  apply TensorProduct.AlgebraTensorModule.ext
  intro z Y
  rw [LinearMap.baseChange_tmul]
  change z ⊗ₜ[ℝ] ⁅X, Y⁆ = (⁅(1 : ℂ) ⊗ₜ[ℝ] X, z ⊗ₜ[ℝ] Y⁆ : 𝔤ℂ)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

variable [T2Space G]

/-- Every real adjoint exponential is the adjoint matrix of an element
of the identity component. -/
theorem exists_complexAdjointMatrix_eq_exp (X : 𝔤) :
    ∃ g ∈ connectedComponent (1 : G),
      complexAdjointMatrix I g =
        NormedSpace.exp (complexAdjointLieMatrix I ((1 : ℂ) ⊗ₜ[ℝ] X)) := by
  obtain ⟨γ, h0, hmul, hcurve, hchart⟩ := exists_oneParameterSubgroup_isMIntegralCurve X
  let M : ℝ → Mat := complexAdjointMatrix I ∘ γ
  let D : Mat := complexAdjointLieMatrix I ((1 : ℂ) ⊗ₜ[ℝ] X)
  have hA := hasDerivAt_groupTangentConjugation I h0 hcurve.continuous.continuousAt hchart
  have hD : HasDerivAt M D 0 := by
    rw [show D = complexAdjointMatrixLinear (G := G) I (continuousLieAdjoint (G := G) I X)
      from (complexAdjointMatrixLinear_apply_adjoint I X).symm]
    exact (complexAdjointMatrixLinear (G := G) I).hasFDerivAt.comp_hasDerivAt 0 hA
  have hM0 : M 0 = 1 := by
    change complexAdjointMatrix I (γ 0) = 1
    rw [h0, map_one]
  have hMmul (s t : ℝ) : M (s + t) = M s * M t := by
    change complexAdjointMatrix I (γ (s + t)) =
      complexAdjointMatrix I (γ s) * complexAdjointMatrix I (γ t)
    rw [hmul, map_mul]
  have hM : Continuous M := by
    rw [continuous_iff_continuousAt]
    intro t
    have hshift : ContinuousAt (fun s : ℝ => M (s - t)) t :=
      hD.continuousAt.comp_of_eq (continuousAt_id.sub continuousAt_const) (sub_self t)
    have hprod := hshift.mul (continuousAt_const (y := M t))
    convert hprod using 1
    funext s
    change M s = M (s - t) * M t
    rw [← hMmul, sub_add_cancel]
  obtain ⟨A, hAexp, _⟩ := exists_exp_of_continuous_add_mul M hM hM0 hMmul
  have hAderiv : HasDerivAt M A 0 := by
    rw [funext hAexp]
    have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    convert! h
  have hAD := hAderiv.unique hD
  refine ⟨γ 1, (isConnected_range hcurve.continuous).subset_connectedComponent
    ⟨0, h0⟩ ⟨1, rfl⟩, ?_⟩
  change M 1 = NormedSpace.exp D
  convert! hAexp 1 using 2
  rw [hAD, one_smul]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- The regular locus of a boundaryless Harish-Chandra class group is Haar conull. -/
theorem measure_zero_not_isHarishChandraRegular_of_harishChandraClass
    (hclass : IsHarishChandraClass (G := G) I)
    (μ : Measure G) [μ.IsHaarMeasure] : μ {g | ¬ IsHarishChandraRegular I g} = 0 :=
  measure_zero_not_isHarishChandraRegular_of_real_adjoint_exp I hclass
    (exists_complexAdjointMatrix_eq_exp I) μ

end Langlands.Archimedean
