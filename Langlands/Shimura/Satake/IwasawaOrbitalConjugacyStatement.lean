import Langlands.Shimura.Satake.CartanSatake

/-! # Conjugation of discrete orbital supports -/

set_option autoImplicit false

namespace Langlands.Shimura.SatakeAlgebra

open Langlands.Shimura.LevelHecke

variable {G : Type*} [Group G] {K B : Subgroup G}
variable {Λ : Type*} [AddCommGroup Λ] {Ω : Type*} [CommRing Ω]

/-- Evaluate a Hecke function on the conjugate of `d` by a representative of `q`. -/
noncomputable def orbitalValue (a : LevelHeckeAlgebra Ω K) (d : G) (q : G ⧸ K) : Ω :=
  heckeFun a (((Quotient.out q)⁻¹ * d * Quotient.out q : G) : G ⧸ K)

/-- The valuation-zero cosets at which conjugating `d` gives a nonzero test value. -/
def IwasawaValuation.orbitalSupport (ν : IwasawaValuation K B Λ)
    (a : LevelHeckeAlgebra Ω K) (d : G) : Set (G ⧸ K) :=
  {q | ν.coset q = 0 ∧ orbitalValue a d q ≠ 0}

/-- A normalizer of the chosen cocharacter representatives transports the discrete
orbital support of a point commuting with those representatives. -/
def IwasawaOrbitalConjugacyStatement (ν : IwasawaValuation K B Λ) (Ω : Type*)
    [CommRing Ω] : Prop :=
  ∀ (t : Multiplicative Λ →* G), (∀ l : Λ, t (Multiplicative.ofAdd l) ∈ B) →
    (∀ l : Λ, ν (t (Multiplicative.ofAdd l)) = l) →
    ∀ (w : G) (perm : Λ ≃ Λ),
      (∀ l : Λ, w * t (Multiplicative.ofAdd l) =
        t (Multiplicative.ofAdd (perm l)) * w) →
      ∀ (d : G), (∀ l : Λ, Commute (t (Multiplicative.ofAdd l)) d) →
        ∀ a : LevelHeckeAlgebra Ω K,
          Nonempty (ν.orbitalSupport a d ≃ ν.orbitalSupport a (w * d * w⁻¹))

end Langlands.Shimura.SatakeAlgebra
