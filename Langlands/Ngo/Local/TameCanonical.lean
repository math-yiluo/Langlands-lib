import Langlands.Ngo.Local.TameNeutralReduction
import Langlands.Ngo.Local.TameTransport

/-! # The canonical tame quotient on points equivariant under all inertia -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v w z

/-- Characters of the split torus with values in the splitting field and descent
under the full group acting through this field. -/
def inertiaTorus {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] {I : Type w} [Group I] {X : Type u} [AddCommGroup X]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (ρ : Representation ℤ I X) :
    Subgroup (Multiplicative X →* Lˣ) :=
  ⨅ i : I, tameTorus (ρ i) (θ i)

/-- The quotient characterized simultaneously in all choices of tame coordinates and
compatible rotations. Its kernel consists of integral characters with neutral reduction. -/
def TameCanonicalStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L]
    {I : Type w} [Group I] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {Y : Type z} [AddCommGroup Y] (θ : I →* (L ≃ₐ[LaurentSeries K] L))
    (ρ : Representation ℤ I X) (τ : Representation ℤ I Y) (e : Y ≃ₗ[ℤ] (X →ₗ[ℤ] ℤ)),
    (∀ i j, θ i = θ j → ρ i = ρ j) → (∀ i y x, e (τ i y) (ρ i x) = e y x) →
    (∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ g)) →
    ∃! f : inertiaTorus θ ρ →* Multiplicative τ.Coinvariants, Function.Surjective f ∧
      ∀ (d : Coordinates K L) (η : Kˣ) (i : I),
        IsPrimitiveRoot (η : K) (Module.finrank (LaurentSeries K) L) → IsGenerator d η (θ i) →
        (∀ p y, f p = ofAdd (Coinvariants.mk τ y) ↔ tameRepresents d η (ρ i) p.val (e y)) ∧
        ∀ p, f p = 1 ↔
          ∃ (q : Multiplicative X →* (integralClosure (PowerSeries K) L)ˣ)
            (r : fixedDualPoints ρ K), (integralUnit K L).comp q = p.val ∧
              r.val = (tameResidue d).comp q ∧
              fixedTorusSpecPoint ρ r ∈ connectedComponent (fixedTorusSpecPoint ρ (1 : fixedDualPoints ρ K))

end Langlands.Ngo.Local
