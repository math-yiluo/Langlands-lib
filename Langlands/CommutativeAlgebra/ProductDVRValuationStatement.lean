import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Valuations on products of discretely valued fields -/

namespace Langlands.CommutativeAlgebra

universe u v w a b

/-- The component labelling and normalized unit valuations for compatible product
presentations of a ring of integers and its total quotient ring. -/
def ProductDVRValuationStatement : Prop :=
  ∀ {R : Type u} {E : Type v} [CommRing R] [CommRing E] (g : R →+* E)
    {ι : Type w} [Finite ι] (D : ι → Type a) (L : ι → Type b)
    [∀ i, CommRing (D i)] [∀ i, IsDomain (D i)] [∀ i, IsDiscreteValuationRing (D i)]
    [∀ i, Field (L i)] [∀ i, Algebra (D i) (L i)] [∀ i, IsFractionRing (D i) (L i)]
    (e : R ≃+* ∀ i, D i) (f : E ≃+* ∀ i, L i),
    (∀ x i, f (g x) i = algebraMap (D i) (L i) (e x i)) →
    ∃ (c : ι ≃ ConnectedComponents (PrimeSpectrum R))
      (v : Eˣ →* Multiplicative (ConnectedComponents (PrimeSpectrum R) → ℤ)),
      (∀ i (p : PrimeSpectrum (D i)),
        ConnectedComponents.mk (PrimeSpectrum.comap ((Pi.evalRingHom D i).comp e.toRingHom) p) =
          c i) ∧
      (∀ i, ∃ π : D i, Irreducible π ∧ ∀ x : Eˣ, ∃ u : (D i)ˣ,
        f x.val i = u • (algebraMap (D i) (L i) π) ^ ((v x).toAdd (c i))) ∧
      Function.Surjective v ∧ v.ker = (Units.map g.toMonoidHom).range

end Langlands.CommutativeAlgebra
