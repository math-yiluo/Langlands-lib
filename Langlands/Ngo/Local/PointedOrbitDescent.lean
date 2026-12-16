import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! # Descent from an orbit of points of a finite algebra -/

noncomputable section

namespace Langlands.Ngo.Local

universe u v w z t r

/-- Evaluate at each point of the right orbit of `x` under the left action on functions. -/
def orbitEvaluation {F : Type u} [Field F] {C : Type v} [CommRing C] [Algebra F C]
    {L : Type w} [Field L] [Algebra F L] {W : Type z} [Group W]
    (ρ : W →* (C →ₐ[F] C)) (x : C →ₐ[F] L) : C →ₐ[F] (W → L) :=
  AlgHom.pi fun w => x.comp (ρ w)

/-- If the orbit has as many distinct points as the dimension of the algebra, its
values recover the algebra, with descent given by the pointed monodromy relation.
Integrality can be checked on these values. -/
def PointedOrbitDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] {C : Type v} [CommRing C] [Algebra F C] [FiniteDimensional F C]
    {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    {W : Type z} [Group W] [Finite W] {I : Type t} [Group I]
    (ρ : W →* (C →ₐ[F] C)) (x : C →ₐ[F] L) (θ : I →* (L ≃ₐ[F] L)) (π : I →* W),
    Module.finrank F C = Nat.card W → Function.Injective (fun w => x.comp (ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (x a) = x (ρ (π i) a)) →
    Function.Injective (orbitEvaluation ρ x) ∧
    (∀ p : W → L, (∃! a, orbitEvaluation ρ x a = p) ↔
      ∀ i w, θ i (p w) = p (π i * w)) ∧
    ∀ (R : Type r) [CommRing R] [Algebra R F] [Algebra R C] [Algebra R L]
      [IsScalarTower R F C] [IsScalarTower R F L] (a : C),
      IsIntegral R a ↔ ∀ w, IsIntegral R (x (ρ w a))

end Langlands.Ngo.Local
