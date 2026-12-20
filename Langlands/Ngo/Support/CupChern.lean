import Langlands.Geometry.FirstChern
import Langlands.Ngo.Support.ProperCup

/-! # The Kummer class in the ordinary cup ring -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry Langlands.Geometry.Perverse Langlands.CategoryTheory

universe u

namespace Langlands.Ngo.Support

attribute [local instance] cupAdditive

variable (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K).Prime]
  [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- A trivialization of the shifted Tate line used for the first Chern class. -/
abbrev CupTwistIso :=
  boundedConstructibleTateTwist ℓ X 1 2 ≅ (shiftFunctor _ (2 : ℤ)).obj (𝟙_ (Db ℓ X.left))

/-- The Kummer first Chern class with the twist removed by a specified isomorphism. -/
def cupChern (t : CupTwistIso ℓ X) (L : X.left.Pic) : cupGroup ℓ X 2 :=
  firstChern ℓ X L ≫ t.hom

/-- Existence of a trivialization over a separably closed field, independence
of vanishing of powers, and pullback of the untwisted class. -/
def CupChernStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K).Prime]
    [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom],
    (IsSepClosed K → Nonempty (CupTwistIso ℓ X)) ∧
    ∀ t : CupTwistIso ℓ X,
      (∀ (s : CupTwistIso ℓ X) (L : X.left.Pic) (d : ℕ),
        (ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) 2 (cupChern ℓ X t L)) ^ d = 0 ↔
        (ShiftedEnd.incl (𝟙_ (Db ℓ X.left)) 2 (cupChern ℓ X s L)) ^ d = 0) ∧
      ∀ (Y : Over (Spec (.of K))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
        [IsSeparated Y.hom] (g : Y ⟶ X), ∃ s : CupTwistIso ℓ Y,
          ∀ L : X.left.Pic, cupMap ℓ 2 g (cupChern ℓ X t L) =
            cupChern ℓ Y s (Scheme.Pic.map g.left L)

end Langlands.Ngo.Support
