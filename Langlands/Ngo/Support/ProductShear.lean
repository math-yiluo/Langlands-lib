import Langlands.Ngo.Support.RelativeCap

/-! # The change of product coordinates with one Tate comparison -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse Langlands.GroupScheme

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 900000

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S G X Z : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  {p : Z ⟶ G} {q m : Z ⟶ X} {g : G ⟶ S} {f : X ⟶ S}

local notation "L" => boundedConstructibleLowerShriek ℓ

/-- Use a single identification of the first Tate source on the product
for both Künneth isomorphisms. -/
def IsProductShear (sq : IsPullback p q g f) (sa : IsPullback p m g f) (d : ℕ)
    (e : (relativeHomology ℓ g d ⊗ relativeCompact ℓ f) ≅
      (relativeHomology ℓ g d ⊗ relativeCompact ℓ f)) : Prop :=
  ∀ r, e.hom ≫ relativeKunnethMap ℓ sa d r =
    relativeKunnethMap ℓ sq d r ≫ (relativeTransfer ℓ (sq.w.symm.trans sa.w) d).hom

/-- Action on the product followed by the trace on the first factor. -/
def IsShearCap (sq : IsPullback p q g f) (sa : IsPullback p m g f) (d : ℕ)
    (c : relativeHomology ℓ g d ⊗ relativeCompact ℓ f ⟶ relativeCompact ℓ f) : Prop :=
  ∃ e, IsProductShear ℓ sq sa d e ∧
    c = e.hom ≫ smoothTrace ℓ g d ▷ relativeCompact ℓ f ≫ (λ_ (relativeCompact ℓ f)).hom

/-- The shear is independent of a common comparison. Its cap is computed
by any comparison normalized for integration in the action coordinates. -/
def ProductShearStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q m : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S)
    (sq : IsPullback p q g f) (sa : IsPullback p m g f) (d : ℕ)
    [SmoothOfRelativeDimension d g.left],
    (∃! e, IsProductShear ℓ sq sa d e) ∧ (∃! c, IsShearCap ℓ sq sa d c) ∧
    (∀ (e : (relativeHomology ℓ g d ⊗ relativeCompact ℓ f) ≅
        (relativeHomology ℓ g d ⊗ relativeCompact ℓ f)) r,
      e.hom ≫ relativeKunnethMap ℓ sa d r =
         relativeKunnethMap ℓ sq d r ≫ (relativeTransfer ℓ (sq.w.symm.trans sa.w) d).hom →
      IsProductShear ℓ sq sa d e) ∧
    ∀ r, IsRelativeTraceComparison ℓ sa d r → ∀ c, IsShearCap ℓ sq sa d c ↔
      c = relativeKunnethMap ℓ sq d r ≫ (relativeTransfer ℓ (sq.w.symm.trans sa.w) d).hom ≫
        (boundedConstructibleLowerShriek ℓ f).map (smoothTrace ℓ m d)

end Langlands.Ngo.Support
