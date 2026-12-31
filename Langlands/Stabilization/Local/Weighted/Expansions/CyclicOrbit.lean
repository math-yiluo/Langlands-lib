import Langlands.Stabilization.Local.Weighted.Expansions.CyclicCommutant

/-! # Action of the normalizer on restriction coordinates -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

namespace CyclicOrbit

/-- An equivariant direct sum of disjoint simple representations. -/
structure Decomposition {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ G V) where
  m : ℕ
  W : Fin m → Type v
  [add : ∀ j, AddCommGroup (W j)]
  [mod : ∀ j, Module ℂ (W j)]
  rep : ∀ j, Representation ℂ G (W j)
  irr : ∀ j, (rep j).IsIrreducible
  disjoint : ∀ j k, j ≠ k → ∀ f : (rep j).IntertwiningMap (rep k), f = 0
  E : V ≃ₗ[ℂ] (∀ j, W j)
  equivariant : ∀ g v j, E (π g v) j = rep j g (E v j)

attribute [instance] Decomposition.add Decomposition.mod

/-- Each output coordinate of the automorphism uses exactly the
input coordinate prescribed by the permutation. -/
def Decomposition.Transports {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} (C : Decomposition π) (B : V ≃ₗ[ℂ] V)
    (σ : Equiv.Perm (Fin C.m)) : Prop :=
  ∀ j k, σ j = k ↔ ∃ A : C.W j ≃ₗ[ℂ] C.W k, ∀ v, C.E (B v) k = A (C.E v j)

end CyclicOrbit

open CyclicOrbit

/-- The permutation rule in (6),(7), together with the transitivity of
the constituents of an irreducible representation on cyclic restriction. -/
def CyclicOrbitStatement : Prop :=
  (∀ {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ G V} (C : Decomposition π) (B : V ≃ₗ[ℂ] V) (α : G ≃* G),
    (∀ g v, B (π g v) = π (α g) (B v)) →
    ∃! σ : Equiv.Perm (Fin C.m), C.Transports B σ) ∧
  ∀ {H : Type u} [Group H] [TopologicalSpace H] (N : Subgroup H)
    [N.Normal] [N.FiniteIndex] [IsCyclic (H ⧸ N)]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ H V),
    IsAdmissible ρ → ρ.IsIrreducible →
    ∃ C : Decomposition (ρ.comp N.subtype), 0 < C.m ∧
      ∀ j k, ∃ (g : H) (A : C.W j ≃ₗ[ℂ] C.W k), ∀ v, C.E (ρ g v) k = A (C.E v j)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CyclicOrbitStatement
