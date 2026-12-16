import Langlands.AlgebraicGeometry.AdicAffinePoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Lifting maps into a generically étale finite flat scheme -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace Langlands.AlgebraicGeometry

open AdicAffinePoints

/-- The base map factors through the closed subscheme cut out by `I ^ (n + 1)`. -/
def FactorsModPow {R : Type u} [CommRing R] (I : Ideal R) (n : ℕ)
    {Z : Scheme.{u}} (r : Z ⟶ Spec (CommRingCat.of R)) : Prop :=
  ∃ b : Z ⟶ quotientSpec I n, b ≫ quotientMap I n = r

/-- A bound for lifting maps to a fixed generically étale finite flat target,
uniform in all finite flat sources, with uniqueness at the intermediate precision. -/
def DvrFiniteFlatLiftingStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsAdicComplete (maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
    (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of R)), IsFinite p → Flat p →
    Etale (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) →
    ∀ m : ℕ, ∃ n N : ℕ, m ≤ n ∧ n < N ∧
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of R)), IsFinite q → Flat q →
        let i := quotientMap (maximalIdeal R) N
        ∀ F : pullback i q ⟶ X, F ≫ p = pullback.snd i q ≫ q →
          ∃! g : Y ⟶ X, g ≫ p = q ∧
            ∀ (Z : Scheme.{u}) (z : Z ⟶ pullback i q),
              FactorsModPow (maximalIdeal R) n (z ≫ pullback.snd i q ≫ q) →
              z ≫ pullback.snd i q ≫ g = z ≫ F

end Langlands.AlgebraicGeometry
