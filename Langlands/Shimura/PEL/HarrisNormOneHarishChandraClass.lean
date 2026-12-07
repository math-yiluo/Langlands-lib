import Langlands.Algebra.ComplexMatrixExponentialGeneration
import Langlands.Representation.Archimedean.HarishChandraClass
import Langlands.Shimura.PEL.HarrisNormOneTemperedDerived
import Langlands.Shimura.PEL.HarrisNormOneTemperedReductivity

/-! # The norm-one Harris group is of the Harish-Chandra class -/

noncomputable section

open NumberField Algebra NormedSpace
open Langlands.Archimedean Langlands.Geometry.Manifold
open scoped Classical ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "𝔧" => normOneMatrixLie D C
local notation "I₁" => 𝓘(ℝ, ↥𝔧)
local notation "𝔤" => GroupLieAlgebra I₁ G₁

private local instance : ChartedSpace ↥𝔧 G₁ := normOneChartedSpace D C
private local instance : LieGroup I₁ ∞ G₁ := normOneLieGroup D C
private local instance : LieGroup I₁ (minSmoothness ℝ 3) G₁ := LieGroup.of_le (n := ∞) (by simp)
private local instance : CompleteSpace ↥𝔧 := FiniteDimensional.complete ℝ _

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 800000 in
/-- Every component of the norm-one group acts by inner complex adjoints. -/
theorem hasInnerComplexAdjoint_normOne : HasInnerComplexAdjoint (G := G₁) I₁ := by
  let S := ComplexGroupLieAlgebra I₁ G₁
  let b := (Module.finBasis ℝ 𝔤).baseChange ℂ
  let e := normOneComplexTangentEquiv D C
  let bM := b.map e.toLinearEquiv
  have hmatrix (f : Module.End ℂ S) (fM : Module.End ℂ M)
      (h : ∀ X : S, e (f X) = fM (e X)) :
      LinearMap.toMatrix bM bM fM = LinearMap.toMatrix b b f := by
    ext i j
    simp only [LinearMap.toMatrix_apply]
    change b.repr (e.symm (fM (e (b j)))) i = b.repr (f (b j)) i
    rw [← h, e.symm_apply_apply]
  intro g
  let U := normOneMatrixUnit D C g
  obtain ⟨L, hL⟩ := Langlands.Algebra.exists_list_exp_eq_matrixProduct U
  refine ⟨L.map e.symm, ?_⟩
  have hconj := hmatrix (complexGroupAdjoint I₁ g)
    (LinearMap.mulLeftRight ℂ (U.val, U.inv)) (by
      intro X
      have hU : U.inv = normOneMatrixRealization D C g⁻¹ := by
        change ((normOneMatrixUnit D C g)⁻¹).val = (normOneMatrixUnit D C g⁻¹).val
        rw [map_inv]
      change e (complexGroupAdjoint I₁ g X) = U.val * e X * U.inv
      rw [hU]
      exact normOneComplexTangentEquiv_conjugation D C g X)
  have had (x : M) := hmatrix (LieAlgebra.ad ℂ S (e.symm x))
    (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (by
      intro X
      rw [LieAlgebra.ad_apply, e.map_lie, e.apply_symm_apply]
      rfl)
  change LinearMap.toMatrix b b (complexGroupAdjoint I₁ g) =
    ((L.map e.symm).map fun X => exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ S X))).prod
  rw [← hconj, Langlands.Algebra.toMatrix_conjugation_eq_prod_exp bM U L hL, List.map_map]
  simp only [Function.comp_def, had]

/-- The full norm-one Harris group satisfies the conditions of the Harish-Chandra class. -/
theorem isHarishChandraClass_normOne : IsHarishChandraClass (G := G₁) I₁ := by
  refine ⟨normOneTangent_radical_eq_center D C, (connectedComponents_normOne_finite D C).1,
    hasInnerComplexAdjoint_normOne D C, ?_⟩
  unfold identityComponentDerivedSubgroup
  rw [Subgroup.map_subtype_commutator]
  exact finite_center_normOneDerived D C

end Langlands.Shimura.KottwitzReal
