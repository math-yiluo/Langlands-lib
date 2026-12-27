import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic

/-! # Recovering matrix families from scalar coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a

/-- With independent irreducible actions on both sides, each scalar
coefficient occurring in a space of operator families can be multiplied
by any fixed matrix and realized in that space. -/
def MatrixExtractionStatement : Prop :=
  ∀ {K : Type u} [Group K] {V : Type v} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {X : Type a}
    (ρ : Representation ℂ K V) (σ : Representation ℂ K W),
    ρ.IsIrreducible → σ.IsIrreducible →
    ∀ M : Submodule ℂ (X → (V →ₗ[ℂ] W)),
      (∀ F ∈ M, ∀ k, (fun x => (F x).comp (ρ k)) ∈ M) →
      (∀ F ∈ M, ∀ k, (fun x => (σ k).comp (F x)) ∈ M) →
      ∀ g ∈ Submodule.span ℂ {f : X → ℂ | ∃ F ∈ M, ∃ (v : V) (l : W →ₗ[ℂ] ℂ),
          f = fun x => l (F x v)},
        ∀ T : V →ₗ[ℂ] W, (fun x => g x • T) ∈ M

end Langlands.Endoscopy.Archimedean.CompactTransfer
