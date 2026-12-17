import Langlands.Ngo.CentralizerFrames
import Langlands.Ngo.RegularCentralizerComparison
import Langlands.GroupScheme.SectionFunctoriality

/-! # The comparison morphism on outer forms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.ToralTwist.KostantPair

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
  {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
  {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
  {β : D →* p.basedRootDatumAut}
  {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
    (p.basedRootDatumAutLift.comp β))}
  {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
  {U : RelativeVector B.bundle} {T R : Over S}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)
  (q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
    universalCentralizer (adjointAction G))

/-- Agreement with the split comparison on all tests admitting an outer frame. -/
def IsCentralizerComparison
    (r : (baseChange K.pair.characteristic.left).obj (fibreGroup U.adjointAction
      K.pair.sectionMap) ⟶ stabilizerGroup U.adjointAction) : Prop :=
  ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G)
    (g : (Over.map f).obj T ⟶ G.X) (hg : (adjointAction G).act g (x ≫ χ ≫ ε) = x ≫ χ ≫ ε),
    sectionAt U.adjointAction K.pair.characteristic K.pair.sectionMap r
      (B.splitLieFrame V W U s x) (B.splitGroupFrame s g) ((K.fixed_frame_iff s x g).mpr hg) =
        B.splitGroupFrame s (sectionAt (adjointAction G) χ ε q x g hg)

end Langlands.Ngo.ToralTwist.KostantPair

namespace Langlands.Ngo

/-- On a pinned outer twist the split comparison descends uniquely and is equivariant. -/
def TwistedCentralizerComparisonStatement : Prop :=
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
    ∃ q : (baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
        universalCentralizer (adjointAction G),
      IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)) q ∧
      (∃! r, K.IsCentralizerComparison q r) ∧
      ∀ r, K.IsCentralizerComparison q r →
        IsEquivariantExtension U.adjointAction K.pair.characteristic K.pair.sectionMap r

end Langlands.Ngo

