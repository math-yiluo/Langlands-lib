import Langlands.Ngo.Support.RelativeKunneth
import Langlands.GroupScheme.SchemeAction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.ShriekCompositionPadicAlgCl

/-! # Cap product for an action over a variable base -/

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

/-- Both iterated compact images compute the compact image of the Tate source
along the same composite to the base. -/
def relativeTransfer (w : q ≫ f = m ≫ f) (d : ℕ) :
    (L f).obj (relativeHomology ℓ q d) ≅ (L f).obj (relativeHomology ℓ m d) :=
  let T := boundedConstructibleTateTwist ℓ Z d (2 * d)
  ((boundedConstructibleLowerShriekComp_padicAlgCl ℓ q f).symm ≪≫
    eqToIso (congrArg (fun h : Z ⟶ S => L h) w) ≪≫
    boundedConstructibleLowerShriekComp_padicAlgCl ℓ m f).app T

/-- Künneth in the projection coordinates, then integration in the action coordinates. -/
def IsRelativeCap (sq : IsPullback p q g f) (w : q ≫ f = m ≫ f) (d : ℕ)
    (c : relativeHomology ℓ g d ⊗ relativeCompact ℓ f ⟶ relativeCompact ℓ f) : Prop :=
  ∃ r, IsRelativeTraceComparison ℓ sq d r ∧
    c = relativeKunnethMap ℓ sq d r ≫ (relativeTransfer ℓ w d).hom ≫ (L f).map (smoothTrace ℓ m d)

/-- In action coordinates the cap morphism is the projection trace. The
automorphism is specified by both normalized product comparisons. -/
def InActionCoordinates (sq : IsPullback p q g f) (sa : IsPullback p m g f) (d : ℕ)
    (c : relativeHomology ℓ g d ⊗ relativeCompact ℓ f ⟶ relativeCompact ℓ f) : Prop :=
  ∃ e : (relativeHomology ℓ g d ⊗ relativeCompact ℓ f) ≅ (relativeHomology ℓ g d ⊗ relativeCompact ℓ f),
    (∀ r s, IsRelativeTraceComparison ℓ sq d r → IsRelativeTraceComparison ℓ sa d s →
      e.hom ≫ relativeKunnethMap ℓ sa d s =
        relativeKunnethMap ℓ sq d r ≫ (relativeTransfer ℓ (sq.w.symm.trans sa.w) d).hom) ∧
    c = e.hom ≫ smoothTrace ℓ g d ▷ relativeCompact ℓ f ≫ (λ_ (relativeCompact ℓ f)).hom

/-- Regard the structure map of an `S`-scheme as a morphism of schemes over the field. -/
def relativeStructure (S : Over (Spec (.of k))) (Y : Over S.left) :
    (Over.map S.hom).obj Y ⟶ S := Over.homMk Y.hom rfl

/-- The action is smooth and yields a unique cap product computed by transfer
and smooth trace. Changing to action coordinates reduces it to the first-factor trace. -/
def RelativeCapStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S : Over (Spec (.of k)))
    [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (H : GroupScheme S.left) (Y W : Over S.left) (a : SchemeAction H Y),
    let F := Over.map S.hom
    ∀ [LocallyOfFiniteType (F.obj H.X).hom] [QuasiCompact (F.obj H.X).hom] [IsSeparated (F.obj H.X).hom]
      [LocallyOfFiniteType (F.obj Y).hom] [QuasiCompact (F.obj Y).hom] [IsSeparated (F.obj Y).hom]
      [LocallyOfFiniteType (F.obj W).hom] [QuasiCompact (F.obj W).hom] [IsSeparated (F.obj W).hom]
      (p : W ⟶ H.X) (q : W ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d H.X.hom],
      let g := relativeStructure S H.X
      let f := relativeStructure S Y
      let m := F.map (a.act p q)
      ∀ sq : IsPullback (F.map p) (F.map q) g f,
        SmoothOfRelativeDimension d m.left ∧
        ∃ sa : IsPullback (F.map p) m g f,
          (∃! c, IsRelativeCap ℓ sq (sq.w.symm.trans sa.w) d c) ∧
          ∀ c, IsRelativeCap ℓ sq (sq.w.symm.trans sa.w) d c →
            InActionCoordinates ℓ sq sa d c ∧
              (m = F.map q → c = smoothTrace ℓ g d ▷ relativeCompact ℓ f ≫ (λ_ (relativeCompact ℓ f)).hom)

end Langlands.Ngo.Support
