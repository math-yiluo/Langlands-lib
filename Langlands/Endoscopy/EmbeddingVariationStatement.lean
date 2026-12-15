import Langlands.BaseChange.TwistedCharacter.SemidirectTopology
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Central variation of maps between semidirect products over the Weil group -/

open scoped SemidirectProduct

namespace Langlands.Endoscopy

universe u v w

/-- The group-theoretic implication of AGIKMS Lemma E.5.2. The centralizer
hypothesis is the input from Lemma E.5.1. The two maps agree on the dual
subgroup and commute with projection. The last equality exhibits a coboundary
between the resulting cocycle and its translate by the pinned automorphism. -/
def EmbeddingVariationStatement : Prop :=
  ∀ {H : Type u} {G : Type v} {W : Type w}
    [Group H] [Group G] [Group W]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace W]
    [IsTopologicalGroup G]
    (h : W →* MulAut H) (g : W →* MulAut G) (θ : MulAut G)
    (_ : ∀ σ t, θ (g σ t) = g σ (θ t))
    (ξ ξ' : (H ⋊[h] W) →ₜ* (G ⋊[g] W)),
    (∀ p, (ξ p).right = p.right) →
    (∀ p, (ξ' p).right = p.right) →
    (∀ t, ξ' (SemidirectProduct.inl t) = ξ (SemidirectProduct.inl t)) →
    Subgroup.centralizer (Set.range (fun t => (ξ (SemidirectProduct.inl t)).left)) =
      Subgroup.center G →
    (∀ ζ ∈ ({ξ, ξ'} : Set ((H ⋊[h] W) →ₜ* (G ⋊[g] W))),
      ∃ x : Subgroup.center G, ∀ p,
        θ (ζ p).left = (x : G) * (ζ p).left * g p.right (x : G)⁻¹) →
    ∃! α : W → Subgroup.center G, Continuous α ∧
      (∀ σ τ, (α (σ * τ) : G) = (α σ : G) * g σ (α τ)) ∧
      (∀ p, ξ' p = SemidirectProduct.inl (α p.right : G) * ξ p) ∧
      ∃ z : Subgroup.center G, ∀ σ,
        (α σ : G)⁻¹ * θ (α σ) = (z : G)⁻¹ * g σ z

end Langlands.Endoscopy
