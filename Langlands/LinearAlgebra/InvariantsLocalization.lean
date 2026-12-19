import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Exact.Basic

/-! # Descent to invariants in a long exact sequence -/

namespace Langlands.LinearAlgebra

universe u v w

variable {K : Type u} [Field K]

/-- A long exact sequence repeating three terms with the degree increasing by one. -/
structure LongExactRow (A B C : ℤ → ModuleCat.{v} K) where
  f : ∀ i, A i →ₗ[K] B i
  g : ∀ i, B i →ₗ[K] C i
  δ : ∀ i j : ℤ, i + 1 = j → C i →ₗ[K] A j
  exact_fg : ∀ i, Function.Exact (f i) (g i)
  exact_gδ : ∀ i j h, Function.Exact (g i) (δ i j h)
  exact_δf : ∀ i j h, Function.Exact (δ i j h) (f j)

/-- All squares commute, including those at the connecting maps. -/
def LongExactRow.Commutes {A B C A' B' C' : ℤ → ModuleCat.{v} K}
    (r : LongExactRow A B C) (s : LongExactRow A' B' C')
    (a : ∀ i, A i →ₗ[K] A' i) (b : ∀ i, B i →ₗ[K] B' i) (c : ∀ i, C i →ₗ[K] C' i) :
    Prop :=
  (∀ i, b i ∘ₗ r.f i = s.f i ∘ₗ a i) ∧
  (∀ i, c i ∘ₗ r.g i = s.g i ∘ₗ b i) ∧
  ∀ i j h, a j ∘ₗ r.δ i j h = s.δ i j h ∘ₗ c i

/-- The maps identify the source with the subspaces fixed by all operators. -/
def IdentifiesInvariants {A A' : ℤ → ModuleCat.{v} K} {Γ : Type w} [Group Γ]
    (a : ∀ i, A i →ₗ[K] A' i) (α : ∀ i, Γ →* Module.End K (A' i)) : Prop :=
  ∀ i, Function.Injective (a i) ∧
    ∀ v, v ∈ LinearMap.range (a i) ↔ ∀ γ, α i γ v = v

/-- For a map from a row with trivial action, descent to finite group invariants
on the first and third terms implies descent on the middle term. -/
def InvariantsLocalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [CharZero K] (Γ : Type w) [Group Γ] [Finite Γ]
    (A B C A' B' C' : ℤ → ModuleCat.{v} K)
    (r : LongExactRow A B C) (s : LongExactRow A' B' C')
    (a : ∀ i, A i →ₗ[K] A' i) (b : ∀ i, B i →ₗ[K] B' i) (c : ∀ i, C i →ₗ[K] C' i)
    (α : ∀ i, Γ →* Module.End K (A' i)) (β : ∀ i, Γ →* Module.End K (B' i))
    (γ : ∀ i, Γ →* Module.End K (C' i)),
    r.Commutes s a b c →
    (∀ p, s.Commutes s (fun i ↦ α i p) (fun i ↦ β i p) (fun i ↦ γ i p)) →
    (∀ i p x, β i p (b i x) = b i x) →
    IdentifiesInvariants a α → IdentifiesInvariants c γ → IdentifiesInvariants b β

end Langlands.LinearAlgebra
