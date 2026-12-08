import Langlands.Analysis.BilinearFormDeterminant
import Langlands.Geometry.Manifold.LieGroupAdjointModularCharacter
import Langlands.Representation.Archimedean.HarishChandraCharacterConjugation
import Langlands.Representation.Archimedean.HarishChandraClass
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Unimodularity of groups of the Harish-Chandra class -/

noncomputable section

open Function Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory MeasureTheory.Measure
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

private theorem exp_mulVec_eq_self_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (v : ι → ℂ) (h : M *ᵥ v = 0) : NormedSpace.exp M *ᵥ v = v := by
  let F : Matrix ι ι ℂ →L[ℂ] (ι → ℂ) := ((Matrix.mulVecBilin ℂ ℂ).flip v).toContinuousLinearMap
  have hF (N : Matrix ι ι ℂ) : F N = N *ᵥ v := rfl
  change F (NormedSpace.exp M) = v
  rw [congrFun (NormedSpace.exp_eq_tsum ℂ) M, F.map_tsum (NormedSpace.expSeries_summable' M)]
  rw [tsum_eq_single 0]
  · simp [hF, Matrix.one_mulVec]
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hF, Matrix.smul_mulVec, pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G

/-- An inner complex adjoint action fixes every element of the real Lie algebra center. -/
theorem groupTangentConjugation_eq_self_of_mem_center (hInner : HasInnerComplexAdjoint (G := G) I)
    (g : G) (X : 𝔤) (hX : X ∈ LieAlgebra.center ℝ 𝔤) :
    groupTangentConjugation I g X = X := by
  let b := (Module.finBasis ℝ 𝔤).baseChange ℂ
  let Y : 𝔤ℂ := (1 : ℂ) ⊗ₜ[ℝ] X
  let v : Fin (Module.finrank ℝ 𝔤) → ℂ := b.repr Y
  have hBracket (Z : 𝔤ℂ) : ⁅Z, Y⁆ = 0 := by
    induction Z using TensorProduct.inductionOn with
    | tmul z Z =>
      have h := (LieModule.mem_maxTrivSubmodule ℝ 𝔤 𝔤 X).1 hX Z
      simp [Y, h]
    | add Z W hZ hW => rw [add_lie, hZ, hW, add_zero]
  let D (Z : 𝔤ℂ) := LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤ℂ Z)
  have hv (Z : 𝔤ℂ) : D Z *ᵥ v = 0 := by
    change LinearMap.toMatrix b b (LieAlgebra.ad ℂ 𝔤ℂ Z) *ᵥ (b.repr Y : _ → ℂ) = _
    rw [LinearMap.toMatrix_mulVec_repr]
    change (b.repr ⁅Z, Y⁆ : _ → ℂ) = _
    simp [hBracket Z]
  have hProd (L : List 𝔤ℂ) : (L.map fun Z => NormedSpace.exp (D Z)).prod *ᵥ v = v := by
    induction L with
    | nil => simp
    | cons Z L hL =>
      rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hL,
        exp_mulVec_eq_self_of_mulVec_eq_zero _ _ (hv Z)]
  obtain ⟨L, hL⟩ := hInner g
  have hMv : LinearMap.toMatrix b b (complexGroupAdjoint I g) *ᵥ v = v := by
    change LinearMap.toMatrix b b (complexGroupAdjoint I g) =
      (L.map fun Z => NormedSpace.exp (D Z)).prod at hL
    rw [hL, hProd]
  have hT : complexGroupAdjoint I g Y = Y := by
    apply b.equivFun.injective
    simpa only [Module.Basis.equivFun_apply, v, LinearMap.toMatrix_mulVec_repr] using hMv
  let P : 𝔤ℂ →ₗ[ℝ] 𝔤 :=
    (TensorProduct.lid ℝ 𝔤).toLinearMap.comp (TensorProduct.map Complex.reLm LinearMap.id)
  have hP (z : 𝔤) : P ((1 : ℂ) ⊗ₜ[ℝ] z) = z := by simp [P]
  change (groupTangentConjugation I g).toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) =
    (1 : ℂ) ⊗ₜ[ℝ] X at hT
  rw [LinearMap.baseChange_tmul] at hT
  have h := congrArg P hT
  rw [hP, hP] at h
  exact h

/-- The absolute real adjoint determinant of a group of the Harish-Chandra class is one. -/
theorem absDet_groupTangentConjugation_eq_one_of_harishChandraClass
    (hG : IsHarishChandraClass (G := G) I) (g : G) :
    |(groupTangentConjugation I g).toLinearMap.det| = 1 := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨hRad, _, hInner, _⟩ := hG
  apply abs_det_eq_one_of_bilinForm_invariance (killingForm ℝ 𝔤)
  · exact ⟨LieModule.traceForm_comm ℝ 𝔤 𝔤⟩
  · exact LieAlgebra.killingForm_of_equiv_apply (groupTangentConjugationLieEquiv I g)
  · intro X hX
    apply groupTangentConjugation_eq_self_of_mem_center I hInner g X
    rw [← hRad]
    apply LieAlgebra.killingCompl_top_le_radical ℝ 𝔤
    refine (LieIdeal.mem_killingCompl ℝ 𝔤 ⊤).2 (fun Y _ => ?_)
    exact (LieModule.traceForm_comm ℝ 𝔤 𝔤 Y X).trans
      (LinearMap.congr_fun (LinearMap.mem_ker.mp hX) Y)

variable [I.Boundaryless] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

/-- Every left Haar measure on a boundaryless group of the Harish-Chandra class
is preserved under conjugation. -/
theorem map_conjugation_eq_of_harishChandraClass
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure] (g : G) :
    μ.map (fun x : G => g * x * g⁻¹) = μ := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have hmod : modularCharacterFun g⁻¹ = 1 := by
    apply NNReal.coe_injective
    exact (modularCharacter_eq_absDet_groupTangentConjugation I g⁻¹).trans
      (absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hG g⁻¹)
  simpa only [inv_inv, hmod, one_smul] using
    map_inv_conjugation_eq_modularCharacter_smul μ g⁻¹

open Langlands.Analysis.OperatorIdeals in
/-- On a group of the Harish-Chandra class the trace of a trace-class integrated
test is invariant under conjugation. -/
theorem operatorTrace_conjugate_of_harishChandraClass
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {K : Subgroup G} (π : IrreducibleUnitaryHilbertRepresentation G K) (g : G)
    (f : ManifoldTestFunction I G) (hTrace : IsTraceClass (π.integratedAction I μ f)) :
    operatorTrace (π.integratedAction I μ (conjugateManifoldTest I g f)) =
      operatorTrace (π.integratedAction I μ f) :=
  π.operatorTrace_integratedAction_conjugate_of_map_eq I μ g
    (map_conjugation_eq_of_harishChandraClass I hG μ g) f hTrace

universe uE uH uG

/-- Every left Haar measure on a boundaryless group of the Harish-Chandra class is
conjugation invariant. -/
def HarishChandraUnimodularStatement : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (H : Type uH) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (G : Type uG) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace H G] [LieGroup I ∞ G] [MeasurableSpace G] [BorelSpace G],
    IsHarishChandraClass (G := G) I → ∀ (μ : Measure G) [μ.IsHaarMeasure] (g : G),
      μ.map (fun x : G => g * x * g⁻¹) = μ

theorem harishChandraUnimodular : HarishChandraUnimodularStatement.{uE, uH, uG} := by
  intro E _ _ _ H _ I _ G _ _ _ _ _ _ _ _ hG μ _ g
  exact map_conjugation_eq_of_harishChandraClass I hG μ g

end Langlands.Archimedean
