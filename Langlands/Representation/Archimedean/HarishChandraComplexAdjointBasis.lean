import Langlands.Geometry.Manifold.AdjointOneParameterExponential
import Langlands.Geometry.Manifold.BoundarylessExponential
import Langlands.Representation.Archimedean.HarishChandraAdjointExponential
import Langlands.Representation.Archimedean.HarishChandraEnvelopingAdjoint

noncomputable section

open Function LieAlgebra Module NormedSpace Polynomial
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.Archimedean

open Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G

private def complexAdjointEndomorphism : G →* Module.End ℂ 𝔤ℂ :=
  (Module.End.baseChangeHom ℝ ℂ 𝔤).toMonoidHom.comp
    (tangentAdjointRepresentation (E := E) (G := G) I)

/-- The complex group adjoint operator as a Lie algebra automorphism. -/
def complexAdjointLieEquiv (g : G) : 𝔤ℂ ≃ₗ⁅ℂ⁆ 𝔤ℂ := by
  let A := complexAdjointEndomorphism (G := G) I
  have hl (x : 𝔤ℂ) : A g⁻¹ (A g x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hr (x : 𝔤ℂ) : A g (A g⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  exact LieEquiv.ofBijective (complexAdjointLieHom I g)
    ⟨(show LeftInverse (A g⁻¹) (A g) from hl).injective,
      (show RightInverse (A g⁻¹) (A g) from hr).surjective⟩

@[simp]
theorem complexAdjointLieEquiv_toLinearMap (g : G) :
    (complexAdjointLieEquiv I g).toLinearMap = complexGroupAdjoint I g := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex group adjoint matrix in a specified basis. -/
def complexAdjointMatrixInBasis (c : Basis ι ℂ 𝔤ℂ) : G →* Matrix ι ι ℂ :=
  (LinearMap.toMatrixAlgEquiv c).toMonoidHom.comp (complexAdjointEndomorphism (G := G) I)

omit [FiniteDimensional ℝ E] in
@[simp]
theorem complexAdjointMatrixInBasis_apply (c : Basis ι ℂ 𝔤ℂ) (g : G) :
    complexAdjointMatrixInBasis I c g = LinearMap.toMatrix c c (complexGroupAdjoint I g) := rfl

/-- Taking a shifted adjoint characteristic coefficient is compatible
    with complexification and choice of complex basis. -/
theorem coeff_charpoly_complexAdjointMatrixInBasis_sub_one (c : Basis ι ℂ 𝔤ℂ) (g : G) (j : ℕ) :
    (complexAdjointMatrixInBasis I c g - 1).charpoly.coeff j =
      ((shiftedAdjointCharpoly I g).coeff j : ℂ) := by
  let A : Module.End ℝ 𝔤 := (groupTangentConjugation I g).toLinearMap
  let F := Module.End.baseChangeHom ℝ ℂ 𝔤
  let M := LinearMap.toMatrixAlgEquiv c
  have h : complexAdjointMatrixInBasis I c g - 1 = M ((A - 1).baseChange ℂ) := by
    change M (F A) - 1 = M (F (A - 1))
    rw [map_sub, map_sub, map_one, map_one]
  rw [h]
  change (LinearMap.toMatrix c c ((A - 1).baseChange ℂ)).charpoly.coeff j = _
  rw [LinearMap.charpoly_toMatrix, LinearMap.charpoly_baseChange, Polynomial.coeff_map]
  rfl

variable [I.Boundaryless] [T2Space G]

set_option maxHeartbeats 1300000 in
/-- The group adjoint of the time-one exponential is the matrix exponential
    of the complexified infinitesimal adjoint map in any complex basis. -/
theorem complexAdjointMatrixInBasis_boundarylessExponential (c : Basis ι ℂ 𝔤ℂ) (X : 𝔤) :
    complexAdjointMatrixInBasis I c (boundarylessExponential (G := G) I (X : E)) =
      exp (LinearMap.toMatrix c c (ad ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] X))) := by
  let M := LinearMap.toMatrixAlgEquiv c
  let B := Module.End.baseChangeHom ℝ ℂ 𝔤
  let F : (E →L[ℝ] E) →+* Matrix ι ι ℂ :=
    M.toAlgHom.toRingHom.comp (B.toRingHom.comp ContinuousLinearMap.toLinearMapRingHom)
  let forget : (E →L[ℝ] E) →ₗ[ℝ] Module.End ℝ 𝔤 :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hF : Continuous F := by
    change Continuous (((M.toLinearMap.restrictScalars ℝ).comp B.toLinearMap).comp forget)
    exact LinearMap.continuous_of_finiteDimensional _
  let T : E →L[ℝ] E := continuousLieAdjoint (G := G) I (X : E)
  have hA := groupTangentConjugation_boundarylessOneParameterSubgroup I X 1
  rw [one_smul] at hA
  have hA' : (groupTangentConjugation I (boundarylessExponential (G := G) I (X : E)) : E →L[ℝ] E) =
      exp T := hA
  have hAd : T.toLinearMap = ad ℝ 𝔤 X := LinearMap.ext (continuousLieAdjoint_apply I X)
  have hbase : (ad ℝ 𝔤 X).baseChange ℂ = ad ℂ 𝔤ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z Y
    rw [LinearMap.baseChange_tmul]
    change z ⊗ₜ[ℝ] ⁅X, Y⁆ = (⁅(1 : ℂ) ⊗ₜ[ℝ] X, z ⊗ₜ[ℝ] Y⁆ : 𝔤ℂ)
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  change F (groupTangentConjugation I (boundarylessExponential (G := G) I (X : E))) = _
  rw [hA', NormedSpace.map_exp F hF]
  congr 1
  exact congrArg (fun S : Module.End ℂ 𝔤ℂ => LinearMap.toMatrix c c S)
    ((congrArg (fun S : Module.End ℝ 𝔤 => S.baseChange ℂ) hAd).trans hbase)

end Langlands.Archimedean
