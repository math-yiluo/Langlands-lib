import Langlands.Algebra.AdjointExponential
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie
import Langlands.Representation.Archimedean.HarishChandraClass

/-! # The complex group adjoint action fixes the enveloping center -/

noncomputable section

open Function Langlands.Algebra Langlands.Geometry.Manifold
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "𝔘" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)

set_option backward.isDefEq.respectTransparency false in
/-- The complex group adjoint operator bundled as a Lie homomorphism. -/
def complexAdjointLieHom (g : G) : 𝔤ℂ →ₗ⁅ℂ⁆ 𝔤ℂ where
  toLinearMap := complexGroupAdjoint I g
  map_lie' := by
    intro U V
    change complexGroupAdjoint I g ⁅U, V⁆ = ⁅complexGroupAdjoint I g U, complexGroupAdjoint I g V⁆
    induction U using TensorProduct.inductionOn generalizing V with
    | tmul a X =>
      induction V using TensorProduct.inductionOn with
      | tmul b Y =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, complexGroupAdjoint, LinearMap.baseChange_tmul]
        exact congrArg (fun Z : 𝔤 => (a * b) ⊗ₜ[ℝ] Z) (groupTangentConjugation_lie I g X Y)
      | add U V hU hV =>
        calc
          _ = complexGroupAdjoint I g (⁅(a ⊗ₜ[ℝ] X : 𝔤ℂ), U⁆ + ⁅(a ⊗ₜ[ℝ] X : 𝔤ℂ), V⁆) :=
            congrArg (complexGroupAdjoint I g) (lie_add (a ⊗ₜ[ℝ] X : 𝔤ℂ) U V)
          _ = _ := by
            rw [map_add, hU, hV, map_add]
            exact (lie_add (complexGroupAdjoint I g (a ⊗ₜ[ℝ] X) : 𝔤ℂ)
              (complexGroupAdjoint I g U) (complexGroupAdjoint I g V)).symm
    | add U W hU hW => simp only [add_lie, map_add, hU, hW]

/-- The action of group conjugation on the complex enveloping algebra. -/
def adjointEnveloping (g : G) : 𝔘 →ₐ[ℂ] 𝔘 :=
  UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (complexAdjointLieHom I g))

theorem adjointEnveloping_ι_tmul (g : G) (c : ℂ) (X : 𝔤) :
    adjointEnveloping I g (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
      UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] groupTangentConjugation I g X) := by
  rw [adjointEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply]
  change UniversalEnvelopingAlgebra.ι ℂ
    ((groupTangentConjugation I g).toLinearMap.baseChange ℂ (c ⊗ₜ[ℝ] X)) = _
  rw [LinearMap.baseChange_tmul]
  rfl

private theorem lift_comp {L : Type*} [LieRing L] [LieAlgebra ℂ L] (A B : L →ₗ⁅ℂ⁆ L) :
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (A.comp B)) =
      (UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp A)).comp
        (UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp B)) := by
  ext Y
  change UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp (A.comp B))
      (UniversalEnvelopingAlgebra.ι ℂ Y) =
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp A)
      (UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp B)
        (UniversalEnvelopingAlgebra.ι ℂ Y))
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
  change UniversalEnvelopingAlgebra.ι ℂ (A (B Y)) =
    UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp A)
      (UniversalEnvelopingAlgebra.ι ℂ (B Y))
  rw [UniversalEnvelopingAlgebra.lift_ι_apply]
  rfl

private theorem product_exp_ad_lift {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ L) (Xs : List L) :
    ∃ B : L →ₗ⁅ℂ⁆ L, LinearMap.toMatrix b b B.toLinearMap =
      (Xs.map fun X => NormedSpace.exp (LinearMap.toMatrix b b (LieAlgebra.ad ℂ L X))).prod ∧
      ∀ z : UniversalEnvelopingAlgebra ℂ L, (∀ a, Commute z a) →
        UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp B) z = z := by
  induction Xs with
  | nil =>
    refine ⟨LieHom.id, ?_, ?_⟩
    · change LinearMap.toMatrix b b 1 = 1
      exact LinearMap.toMatrix_one b
    · have h : UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp LieHom.id) =
          AlgHom.id ℂ (UniversalEnvelopingAlgebra ℂ L) := by
        ext Y
        change UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp LieHom.id)
          (UniversalEnvelopingAlgebra.ι ℂ Y) = UniversalEnvelopingAlgebra.ι ℂ Y
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        rfl
      rw [h]
      exact fun _ _ => rfl
  | cons X Xs ih =>
    obtain ⟨A, hA, hAz⟩ := exists_exp_ad_lift b X
    obtain ⟨B, hB, hBz⟩ := ih
    refine ⟨A.comp B, ?_, fun z hz => ?_⟩
    · change LinearMap.toMatrix b b (A.toLinearMap.comp B.toLinearMap) = _
      rw [LinearMap.toMatrix_comp b b b, hA, hB, List.map_cons, List.prod_cons]
    · rw [lift_comp, AlgHom.comp_apply, hBz z hz, hAz z hz]

/-- When the complex adjoint group acts by inner transformations, the
induced enveloping action fixes every central element. -/
theorem adjointEnveloping_fixes_center (hInner : HasInnerComplexAdjoint (G := G) I)
    (g : G) (z : 𝔘) (hz : ∀ a, Commute z a) : adjointEnveloping I g z = z := by
  let b := (Module.finBasis ℝ 𝔤).baseChange ℂ
  let : FiniteDimensional ℂ 𝔤ℂ := Module.Finite.of_basis b
  obtain ⟨Xs, hXs⟩ := hInner g
  obtain ⟨B, hB, hBz⟩ := product_exp_ad_lift b Xs
  have hEq : complexAdjointLieHom I g = B := by
    have h : LinearMap.toMatrix b b (complexAdjointLieHom I g).toLinearMap =
        LinearMap.toMatrix b b B.toLinearMap := by
      exact hXs.trans hB.symm
    have h' := (LinearMap.toMatrix b b).injective h
    apply LieHom.ext
    intro Y
    exact DFunLike.congr_fun h' Y
  rw [adjointEnveloping, hEq]
  exact hBz z hz

end Langlands.Archimedean
