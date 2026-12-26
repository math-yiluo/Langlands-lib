import Langlands.Representation.Aubert.General.SemidirectModularCharacter

/-! # Restricting parabolic coordinates to a subgroup containing the radical -/

noncomputable section

open Topology Langlands.Aubert.General

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

/-- Restrict a split retraction to the intersection with a subgroup containing
its kernel. A smaller closed Levi group realizing the conjugations of the
full Levi still realizes the conjugations of the restricted Levi. -/
def HeightRetractionStatement : Prop :=
  ∀ {G D L N W : Type u} [Group G] [Group D] [Group L] [Group N] [Group W]
    [TopologicalSpace G] [TopologicalSpace D] [TopologicalSpace L]
    [TopologicalSpace N] [TopologicalSpace W]
    (p : D →* G) (l : L →* D) (n : N →* D) (r : D →* L) (i : W →* L) (H : Subgroup G),
    IsClosedEmbedding p → IsClosedEmbedding l → IsClosedEmbedding n →
    Continuous r → (∀ m, r (l m) = m) → (∀ d, r d = 1 ↔ d ∈ n.range) →
    IsClosedEmbedding i → (∀ x, p (l (i x)) ∈ H) → (∀ z, p (n z) ∈ H) →
    (∀ m : L, ∃ x : W, MulAut.conj (i x) = MulAut.conj m) →
    let P := p.range.subgroupOf H
    let M := (p.comp l).range.subgroupOf H
    let U := (p.comp n).range.subgroupOf H
    IsClosed (P : Set H) ∧ IsClosed (M : Set H) ∧ IsClosed (U : Set H) ∧
    (∃ h : IsSemidirectDecomposition P M U, Continuous h.projection ∧
      ∀ (a : P) (d : D), (a : H).val = p d → (h.projection a : H).val = p (l (r d))) ∧
    (∃ j : W →* M, IsClosedEmbedding j ∧ (∀ x, (j x : H).val = p (l (i x))) ∧
      ∀ m : M, ∃ x : W, ∀ a : M, m⁻¹ * a * m = (j x)⁻¹ * a * j x) ∧
    ∃ e : N ≃ₜ* U, ∀ z, (e z : H).val = p (n z)

end Langlands.Stabilization.Geometric
