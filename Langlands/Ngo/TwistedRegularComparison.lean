import Langlands.Ngo.TwistedRegularOrbit
import Langlands.Ngo.TwistedCentralizerComparison

/-! # The centralizer comparison on the twisted regular open -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

open Langlands.GroupScheme.SchemeAction

/-- The comparison descended from the split form restricts to the canonical
transport isomorphism on the regular locus. -/
def TwistedRegularComparisonStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}, GoodCharacteristic k p.base →
  ∀ {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair p e A B V W U χ ε),
    Smooth (fibreGroup U.adjointAction (openSubschemeι K.regular)).X.hom ∧
    IsCommMonObj (fibreGroup U.adjointAction (openSubschemeι K.regular)).X ∧
    ∀ q, IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) q →
    ∀ r, K.IsCentralizerComparison q r →
      IsSectionExtension U.adjointAction K.pair.characteristic K.pair.sectionMap K.regular r ∧
      IsIso ((baseChange K.regular.ι).map r)

end Langlands.Ngo
