import Langlands.Algebra.EnvelopingTwistedTraceReduction
import Langlands.Geometry.Manifold.BoundarylessConjugationSlice
import Langlands.Representation.Archimedean.HarishChandraRadialConjugationTrace

/-! # Filtered enveloping reduction at a split adjoint operator -/

noncomputable section

open Langlands.Algebra.UniversalEnveloping Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ (ComplexGroupLieAlgebra I G)

/-- The complex Lie subalgebra fixed by the adjoint operator of an element. -/
def complexAdjointFixedSubalgebra (g : G) : LieSubalgebra ℂ 𝔤ℂ where
  toSubmodule := LinearMap.ker (complexGroupAdjoint I g - LinearMap.id)
  lie_mem' := by
    intro x y hx hy
    change complexGroupAdjoint I g x - x = 0 at hx
    change complexGroupAdjoint I g y - y = 0 at hy
    change complexAdjointLieHom I g ⁅x, y⁆ - ⁅x, y⁆ = 0
    rw [LieHom.map_lie, show complexAdjointLieHom I g x = x from sub_eq_zero.mp hx,
      show complexAdjointLieHom I g y = y from sub_eq_zero.mp hy, sub_self]

private theorem split_complexAdjointFixedSubalgebra [I.Boundaryless]
    [T2Space G] (g : G)
    (hs : IsCompl (LinearMap.range (conjugationDifference I g))
      (LinearMap.ker (conjugationDifference I g))) (x : 𝔤ℂ) :
    ∃ m : complexAdjointFixedSubalgebra I g, ∃ y : 𝔤ℂ,
      x - (m : 𝔤ℂ) = y - complexGroupAdjoint I g y := by
  let M := complexAdjointFixedSubalgebra I g
  let A := complexGroupAdjoint I g
  refine TensorProduct.inductionOn x (fun c v ↦ ?_) (fun x y hx hy ↦ ?_)
  · have hmem : (v : E) ∈ LinearMap.range (conjugationDifference I g) ⊔
        LinearMap.ker (conjugationDifference I g) := by
      rw [hs.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hmem
    let B : E →L[ℝ] E := groupTangentConjugation I g
    let C : E →L[ℝ] E := groupTangentConjugation I g⁻¹
    let T : E →ₗ[ℝ] 𝔤ℂ := TensorProduct.mk ℝ ℂ (GroupLieAlgebra I G) c
    have hT (t : E) : A (T t) = T (B t) :=
      LinearMap.baseChange_tmul (A := ℂ) B.toLinearMap c t
    have hC : C z = z := sub_eq_zero.mp (LinearMap.mem_ker.mp hz)
    have hB : B z = z :=
      (congrArg B hC.symm).trans (groupTangentConjugation_apply_inv I g z)
    have hfix : T z ∈ M := by
      change A (T z) - T z = 0
      rw [hT, hB, sub_self]
    refine ⟨⟨T z, hfix⟩, T (C y), ?_⟩
    let z₀ : E := z
    change T (C y - y + z₀) - T z₀ = T (C y) - A (T (C y))
    rw [map_add, add_sub_cancel_right, map_sub, hT,
      show B (C y) = y from groupTangentConjugation_apply_inv I g y]
  · obtain ⟨m, u, hu⟩ := hx
    obtain ⟨n, v, hv⟩ := hy
    refine ⟨m + n, u + v, ?_⟩
    change x + y - ((m : 𝔤ℂ) + (n : 𝔤ℂ)) = u + v - A (u + v)
    rw [add_sub_add_comm, hu, hv, map_add, add_sub_add_comm]

/-- When orbit and fixed directions are complementary, a filtered enveloping
element has a representative in the fixed subalgebra modulo the twisted trace
relations for the complex adjoint operator. -/
theorem exists_filteredAdjointFixedRepresentative [I.Boundaryless]
    [T2Space G] (g : G)
    (hs : IsCompl (LinearMap.range (conjugationDifference I g))
      (LinearMap.ker (conjugationDifference I g))) {d : ℕ} {u : U}
    (hu : u ∈ degreeFiltration ℂ 𝔤ℂ d) :
    ∃ v ∈ degreeFiltration ℂ (complexAdjointFixedSubalgebra I g) d,
      u - envelopingInclusion ℂ (complexAdjointFixedSubalgebra I g) v ∈
        twistedTraceRelationsOfEndomorphism ℂ (complexGroupAdjoint I g) :=
  exists_filteredTwistedTraceRepresentative ℂ _ _
    (split_complexAdjointFixedSubalgebra I g hs) hu

section ModelSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J : Type*} [Group J] [TopologicalSpace J] [T2Space J] [ChartedSpace F J]
  [LieGroup 𝓘(ℝ, F) ∞ J]

local notation "I₀" => 𝓘(ℝ, F)
local notation "𝔧ℂ" => ComplexGroupLieAlgebra I₀ J

/-- On invariant test germs at a split adjoint operator, an enveloping
derivative can be evaluated using only fixed directions and the same order. -/
theorem exists_rightEnvelopingEvaluation_eq_of_adjointSplit
    (g : J) (hs : IsCompl (LinearMap.range (conjugationDifference I₀ g))
      (LinearMap.ker (conjugationDifference I₀ g))) {d : ℕ} {u : UniversalEnvelopingAlgebra ℂ 𝔧ℂ}
    (hu : u ∈ degreeFiltration ℂ 𝔧ℂ d) :
    ∃ v ∈ degreeFiltration ℂ (complexAdjointFixedSubalgebra I₀ g) d,
      ∀ f : ManifoldTestFunction I₀ J, IsConjugationInvariantNear f g →
        rightEnvelopingEvaluation g f u =
          rightEnvelopingEvaluation g f (envelopingInclusion ℂ (complexAdjointFixedSubalgebra I₀ g) v) := by
  obtain ⟨v, hv, hrel⟩ := exists_filteredAdjointFixedRepresentative I₀ g hs hu
  refine ⟨v, hv, fun f hf ↦ ?_⟩
  have hker := twistedTraceRelationsOfEndomorphism_le_ker ℂ (rightEnvelopingEvaluation g f)
    (harishChandraRadialConjugationTrace g f hf) hrel
  have hzero := LinearMap.mem_ker.mp hker
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

end ModelSpace

end Langlands.Archimedean
