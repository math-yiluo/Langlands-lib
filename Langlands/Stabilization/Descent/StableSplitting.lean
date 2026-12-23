import Langlands.Stabilization.TwistedElliptic.StableConjugacy
import Mathlib.NumberTheory.LocalField.Basic

/-! # Stable classes inside a local geometric twisted class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open GroupScheme TwistedElliptic

universe u

/-- Stable classes represented by rational points of the geometric orbit of `p`. -/
def stableClassesInOrbit {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G)
    (θ : G ≅ G) (p : rationalPoints G) : Set (Set (rationalPoints G)) :=
  {O | ∃ (q : rationalPoints G) (x : Geom G), endpoint θ p x = geometricPoint q ∧
    O = {r | StablyConjugate hG θ q r}}

/-- Local finiteness of the splitting of one geometric orbit, used in MW VI.5.1. -/
def StableSplittingStatement : Prop :=
  (∀ (F : Type u) [Field F] [CharZero F] [Finite (Gal F)]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (θ : G ≅ G) (p : rationalPoints G), (stableClassesInOrbit hG θ p).Finite) ∧
  ∀ (F : Type u) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (θ : G ≅ G) (p : rationalPoints G), (stableClassesInOrbit hG θ p).Finite

end Langlands.Stabilization.Descent
