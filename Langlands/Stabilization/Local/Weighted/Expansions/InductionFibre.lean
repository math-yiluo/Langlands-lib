import Langlands.Representation.Induction.Definitions
import Mathlib.Basic.Complex.Basic

/-! # Restricting smooth induction by translated evaluations -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Induction

universe u v w

/-- The common evaluation isomorphism of III.2.4 (4) and (7). The inducing
actions include the normalizing characters. The coordinate maps need only
be jointly invertible after translation by the parabolic factors. -/
def InductionFibreStatement : Prop :=
  ∀ {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [SigmaCompactSpace G]
    [LocallyCompactSpace H] [T2Space H] [SigmaCompactSpace H]
    (i : G →* H), Continuous i →
    ∀ (P : Subgroup H) [CompactSpace (LeftQuotient P)], IsClosed (P : Set H) →
    (∀ x : H, ∃ (p : P) (g : G), x = p.val * i g) →
    ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ P W),
    IsSmooth τ →
    ∀ {J : Type w} [Finite J] {V : J → Type v}
      [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (Q : J → Subgroup G) (σ : ∀ j, Representation ℂ (Q j) (V j))
      (t : J → H) (p : J → P) (s : J → G),
    (∀ j, t j = (p j).val * i (s j)) →
    (∀ j g, g ∈ Q j ↔ t j * i g * (t j)⁻¹ ∈ P) →
    ∀ (ε : ∀ j, W →ₗ[ℂ] V j),
    (∀ j (q : Q j) (a : P), t j * i q.val = a.val * t j →
      ∀ z, ε j (τ a z) = σ j q (ε j z)) →
    Function.Bijective (fun z : W => fun j => ε j (τ (p j) z)) →
    ∃! R : SmoothFunctions P τ ≃ₗ[ℂ] (∀ j, SmoothFunctions (Q j) (σ j)),
      (∀ f j g, eval (Q j) (σ j) (R f j) g = ε j (eval P τ f (t j * i g))) ∧
      ∀ g f j, R (smoothInduced P τ (i g) f) j = smoothInduced (Q j) (σ j) g (R f j)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InductionFibreStatement
