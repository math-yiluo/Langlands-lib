import Langlands.Ngo.TwistedCharacteristic
import Langlands.Ngo.RegularOrbit

/-! # The regular orbit in the Lie scheme of a pinned outer twist -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

namespace ToralTwist.KostantPair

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
  {U : RelativeVector B.bundle}
  {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
  (K : KostantPair p e A B V W U χ ε)

/-- The open cut out by the orbit of the twisted section. In good
characteristic the orbit itself is open. -/
def regular : U.X.left.Opens :=
  ⟨interior (Set.range (sectionOrbit U.adjointAction K.pair.sectionMap).left), isOpen_interior⟩

end ToralTwist.KostantPair

/-- The orbit of the section is smooth onto the regular open. Framed
points pull that open back to the split regular locus. -/
def TwistedRegularOrbitStatement : Prop :=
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
    Set.range (sectionOrbit U.adjointAction K.pair.sectionMap).left = (K.regular : Set _) ∧
    SmoothSectionOrbit U.adjointAction K.pair.sectionMap K.regular ∧
      ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ vectorScheme G),
        (B.splitLieFrame V W U s x).left ⁻¹ᵁ K.regular = x.left ⁻¹ᵁ lieRegular p (adjointAction G)

end Langlands.Ngo
