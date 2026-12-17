import Langlands.Ngo.TwistedCentralizerComparison
import Langlands.GroupScheme.SectionTorsorTwist

/-! # Twisting quotient objects on a pinned outer form -/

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

open Langlands.GroupScheme.FppfTorsor FppfTorsor.TwistBaseChange
attribute [local instance] TwistBaseChange.action

/-- A section comparison supplies a balanced twist on every parameter fibre
of the quotient, with the same image in the target. -/
def ActsOnQuotient {S : Scheme.{u}} {G : GroupScheme S} {Z C : Over S}
    (b : SchemeAction G Z) (χ : Z ⟶ C) (ε : C ⟶ Z)
    (r : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b) : Prop :=
  letI : ModObj G.X Z := b
  ∀ {T : Over S} (c : T ⟶ C)
    (Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε)))
    (L : QuotientObject.Fiber G Z T), OverParameter χ (𝟙 Z) c L →
    ∃ H : SectionTorsorTwist χ ε r c Q L,
      Set.range (point T.hom Z H.B.P.X H.B.a.hom).left =
        Set.range (point T.hom Z L.P.X L.a.hom).left

/-- One descended comparison twists over every parameter, including the singular
orbits. The image of the equivariant map in the Lie scheme is unchanged. -/
def TwistedCentralizerActionStatement : Prop :=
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
      ∃ r, K.IsCentralizerComparison q r ∧
        IsEquivariantExtension U.adjointAction K.pair.characteristic K.pair.sectionMap r ∧
        ActsOnQuotient U.adjointAction K.pair.characteristic K.pair.sectionMap r

end Langlands.Ngo
