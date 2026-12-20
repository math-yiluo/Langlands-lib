import Langlands.GroupScheme.Loop.KostantSymmetry

/-! # The regular orbit in a twisted affine Springer fibre -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.Ngo.ToralTwist
universe u v w z

namespace Langlands.Ngo.Local

/-- The regular subfunctor is a principal homogeneous space for the action
on the whole Springer fibre, with a natural trivialization. -/
def RegularSpringerOrbit {S : Scheme.{u}} {G : GroupScheme S} {V C : Over S}
    {b : SchemeAction G V} {χ : V ⟶ C} {ε : C ⟶ V} {U : V.left.Opens}
    (q : SectionSymmetry b χ ε U) {R : CommRingCat.{u}}
    {r : Spec (CommRingCat.of (PowerSeries R)) ⟶ S} (a : Over.mk r ⟶ C) : Prop :=
  let Z := SpringerDatum.specialize b r (a ≫ ε) U
  ∃ e : q.picard a ⋙ forget CommGrpCat ≅ Z.regularPart.toFunctor,
    ∀ A : CommAlgCat.{u} R,
      (∀ j j' : (q.picard a).obj A,
        Z.regularInclusion.app A (e.hom.app A (j * j')) =
          ((q.action a).action A).smul j (Z.regularInclusion.app A (e.hom.app A j'))) ∧
      Nonempty (Z.regularPart.toFunctor.obj A) ∧
      ∀ z w : Z.regularPart.toFunctor.obj A,
        ∃! j : (q.picard a).obj A,
          ((q.action a).action A).smul j (Z.regularInclusion.app A z) = Z.regularInclusion.app A w

/-- Ngô, Lemma 3.3.1, on every disc for the twisted Kostant pair. -/
def TwistedSpringerOrbitStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (hg : GoodCharacteristic k p.base)
    {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {α : D →* P.Aut} {A : ToralTwist f ρ α}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : KostantPair p e A B V W U χ ε) {R : CommRingCat.{u}}
    {r : Spec (CommRingCat.of (PowerSeries R)) ⟶ S} (a : Over.mk r ⟶ A.base.bundle),
      RegularSpringerOrbit (SectionSymmetry.ofKostant K hg) a

end Langlands.Ngo.Local
