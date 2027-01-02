import Langlands.Ngo.Support.RelativeKunneth
import Langlands.External.Weil435.PoincareDuality.CompactSupportKunneth

/-! # Compact Künneth and integration over a smooth factor -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

set_option maxHeartbeats 900000

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S G X Z : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

local notation "U" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
local notation "L" => boundedConstructibleLowerShriek ℓ
local notation "T" => boundedConstructibleTateTwist ℓ

/-- Identify the compact image of the external product with the iterated
compact image by composition, the unit constraint and a chosen Tate comparison. -/
def compactProductReduction (q : Z ⟶ X) (f : X ⟶ S) (p : Z ⟶ G) (d : ℕ)
    (r : (U p).obj (T G d (2 * d)) ≅ T Z d (2 * d)) :
    (L (q ≫ f)).obj ((U q).obj (𝟙_ _) ⊗ (U p).obj (T G d (2 * d))) ⟶
      (L f).obj (relativeHomology ℓ q d) :=
  let D := (U p).obj (T G d (2 * d))
  let a : (U q).obj (𝟙_ _) ⊗ D ⟶ D :=
    (Functor.Monoidal.εIso (U q)).inv ▷ D ≫ (λ_ D).hom
  let E := (U q).obj (𝟙_ _) ⊗ D
  let b : (L q).obj E ⟶ relativeHomology ℓ q d := (L q).map (a ≫ r.hom)
  let c : (L (q ≫ f)).obj E ⟶ (L f).obj ((L q).obj E) :=
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ q f).hom.app E
  c ≫ (L f).map b

/-- Put the shifted Tate coefficient on the smooth factor and the unit on
`X`. Inverting compact Künneth requires exchanging the two factors first. -/
def compactKunnethProduct {p : Z ⟶ G} {q : Z ⟶ X} {g : G ⟶ S} {f : X ⟶ S}
    (sq : IsPullback p q g f) (d : ℕ) (r : (U p).obj (T G d (2 * d)) ≅ T Z d (2 * d)) :
    relativeHomology ℓ g d ⊗ relativeCompact ℓ f ⟶ (L f).obj (relativeHomology ℓ q d) :=
  (β_ (relativeHomology ℓ g d) (relativeCompact ℓ f)).hom ≫
    (compactSupportKunnethIso ℓ sq (𝟙_ _) (T G d (2 * d))).inv ≫
    compactProductReduction ℓ q f p d r

/-- The comparison with the relative map holds for every choice of the
Tate isomorphism. The integration identity uses the trace-normalized choice. -/
def CompactKunnethTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S)
    (sq : IsPullback p q g f) (d : ℕ),
    (∀ r, compactKunnethProduct ℓ sq d r = relativeKunnethMap ℓ sq d r) ∧
    (SmoothOfRelativeDimension d g.left →
      (∃! r, IsRelativeTraceComparison ℓ sq d r) ∧
      ∀ r, IsRelativeTraceComparison ℓ sq d r →
        compactKunnethProduct ℓ sq d r ≫ (boundedConstructibleLowerShriek ℓ f).map (smoothTrace ℓ q d) =
          smoothTrace ℓ g d ▷ relativeCompact ℓ f ≫ (λ_ (relativeCompact ℓ f)).hom)

end Langlands.Ngo.Support
