import Langlands.Geometry.Perverse.Basic
import WeilConjectures.SmoothPurity.TraceBaseChange
import WeilConjectures.PoincareDuality.ProjectionFormula

/-! # Relative homology and the trace-normalized product isomorphism -/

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

/-- Relative compact homology, with its Tate twist retained. -/
def relativeHomology (g : G ⟶ S) (d : ℕ) : Db ℓ S.left :=
  (L g).obj (T G d (2 * d))

/-- Compact direct image of the coefficient object on `X`. -/
def relativeCompact (f : X ⟶ S) : Db ℓ S.left := (L f).obj (𝟙_ _)

variable {p : Z ⟶ G} {q : Z ⟶ X} {g : G ⟶ S} {f : X ⟶ S}

/-- Base change at the Tate source, followed by the comparison on `Z`. -/
def relativeHomologyMap (sq : IsPullback p q g f) (d : ℕ)
    (r : (U p).obj (T G d (2 * d)) ≅ T Z d (2 * d)) :
    (U f).obj (relativeHomology ℓ g d) ⟶ relativeHomology ℓ q d :=
  let b : (U f).obj ((L g).obj (T G d (2 * d))) ⟶ (L q).obj ((U p).obj (T G d (2 * d))) :=
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq).app (T G d (2 * d))
  let t := (L q).map r.hom
  b ≫ t

/-- The comparison of the two Tate sources must carry the pullback of the
smooth trace to the trace of the projection. -/
def IsRelativeTraceComparison (sq : IsPullback p q g f) (d : ℕ)
    (r : (U p).obj (T G d (2 * d)) ≅ T Z d (2 * d)) : Prop :=
  relativeHomologyMap ℓ sq d r ≫ smoothTrace ℓ q d =
      (U f).map (smoothTrace ℓ g d) ≫ (Functor.Monoidal.εIso (U f)).inv

/-- Exchange the factors, project along `f`, and use compact base change to
express the product as an iterated compact image. -/
def relativeKunnethMap (sq : IsPullback p q g f) (d : ℕ)
    (r : (U p).obj (T G d (2 * d)) ≅ T Z d (2 * d)) :
    relativeHomology ℓ g d ⊗ relativeCompact ℓ f ⟶ (L f).obj (relativeHomology ℓ q d) :=
  let B := relativeHomology ℓ g d
  (β_ B (relativeCompact ℓ f)).hom ≫
    boundedConstructibleExceptionalProjectionMorphism ℓ f (𝟙_ _) B ≫
    (L f).map ((λ_ ((U f).obj B)).hom ≫ relativeHomologyMap ℓ sq d r)

/-- In a cartesian square with smooth first factor there is a unique comparison
preserving trace. It gives an isomorphism under which integration over that
factor is its trace tensored with the identity. -/
def RelativeKunnethStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S G X Z : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [IsSeparated G.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    (p : Z ⟶ G) (q : Z ⟶ X) (g : G ⟶ S) (f : X ⟶ S)
    (sq : IsPullback p q g f) (d : ℕ) [SmoothOfRelativeDimension d g.left],
    SmoothOfRelativeDimension d q.left ∧
    (∃! r, IsRelativeTraceComparison ℓ sq d r) ∧
    ∀ r, IsRelativeTraceComparison ℓ sq d r →
      IsIso (relativeHomologyMap ℓ sq d r) ∧
      IsIso (relativeKunnethMap ℓ sq d r) ∧
      relativeKunnethMap ℓ sq d r ≫ (boundedConstructibleLowerShriek ℓ f).map (smoothTrace ℓ q d) =
        smoothTrace ℓ g d ▷ relativeCompact ℓ f ≫ (λ_ (relativeCompact ℓ f)).hom

end Langlands.Ngo.Support
