import Langlands.Ngo.Local.TwistedSpringerOrbit
import Langlands.Ngo.Local.AffineSpringerAction

/-! # Local Springer actions in a frame of the twisting torsor -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.Loop
open Langlands.Ngo.ToralTwist
universe u v w z

namespace Langlands.Ngo.Local

/-- A disc frame gives split coordinates for the parameter and an
isomorphism of the full local Picard actions in those coordinates. -/
def TwistedSpringerFrameStatement : Prop :=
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
    (K : KostantPair p e A B V W U χ ε)
    (c : SpringerComparison p (adjointAction G) χ ε)
    {R : Type u} [Field R] [Algebra k R]
    {r : Spec (CommRingCat.of (PowerSeries R)) ⟶ S} (a : Over.mk r ⟶ A.base.bundle)
    (s : ρ.F.obj (Opposite.op (Over.mk r))),
      r ≫ f = springerDiscStructure k R →
      ∃ d : DiscParameter R p, d.left = ((A.splitBaseFrame p e s).symm a).left ∧
        Nonempty (Picard.ActionIso (c.action d)
          ((SectionSymmetry.ofKostant K hg).action (k := CommRingCat.of R) a))

end Langlands.Ngo.Local
