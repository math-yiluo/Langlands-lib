import Langlands.Ngo.LinearSpringer.SpectralOrder
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Branches of a monogenic spectral order on a disc -/

namespace Langlands.Ngo.LinearSpringer

universe u

/-- The normalization is a finite free product of rings of integers of the generic
field factors. Their normalized valuations are indexed by its connected components. -/
def SpectralNormalizationStatement : Prop :=
  ∀ {k : Type u} [Field k] (P : Polynomial (PowerSeries k)), P.Monic →
    0 < P.natDegree → (genericPolynomial P).Separable →
    Module.Finite (PowerSeries k) (normalization P) ∧
    Module.Free (PowerSeries k) (normalization P) ∧
    Module.finrank (PowerSeries k) (normalization P) = P.natDegree ∧
    Finite (Branch P) ∧ Nat.card (Branch P) ≤ P.natDegree ∧
    ∃ (ι : Type u) (_ : Fintype ι) (L : ι → Type u) (_ : ∀ i, Field (L i))
      (_ : ∀ i, Algebra (LaurentSeries k) (L i)) (_ : ∀ i, Algebra (PowerSeries k) (L i))
      (_ : ∀ i, IsScalarTower (PowerSeries k) (LaurentSeries k) (L i))
      (f : E P ≃ₐ[LaurentSeries k] ∀ i, L i),
      let D := fun i => ↥(integralClosure (PowerSeries k) (L i))
      (∀ i, Module.Finite (LaurentSeries k) (L i) ∧ Algebra.IsSeparable (LaurentSeries k) (L i) ∧
        IsDiscreteValuationRing (D i) ∧ IsFractionRing (D i) (L i) ∧
        Module.Finite (PowerSeries k) (D i) ∧ Module.Free (PowerSeries k) (D i) ∧
        Module.finrank (PowerSeries k) (D i) = Module.finrank (LaurentSeries k) (L i)) ∧
      (∑ i, Module.finrank (LaurentSeries k) (L i)) = P.natDegree ∧
      ∃ (e : normalization P ≃ₐ[PowerSeries k] ∀ i, D i) (c : ι ≃ Branch P)
        (v : (E P)ˣ →* Multiplicative (Branch P → ℤ)),
        (∀ (x : normalization P) i, f x.val i = algebraMap (D i) (L i) (e x i)) ∧
        (∀ i (p : PrimeSpectrum (D i)),
          ConnectedComponents.mk (PrimeSpectrum.comap ((Pi.evalRingHom D i).comp
            e.toAlgHom.toRingHom) p) = c i) ∧
        (∀ i, ∃ π : D i, Irreducible π ∧ ∀ x : (E P)ˣ, ∃ u : (D i)ˣ,
          f x.val i = u • (algebraMap (D i) (L i) π) ^ ((v x).toAdd (c i))) ∧
        Function.Surjective v ∧
        v.ker = (Units.map (normalization P).val.toMonoidHom).range

end Langlands.Ngo.LinearSpringer
