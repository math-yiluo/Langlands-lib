import Langlands.Ngo.TwistedCharacteristic
import Langlands.Ngo.RegularCentralizer

/-! # Structure of the regular centralizer on a pinned outer twist -/

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

/-- The twisted section group is affine, smooth and commutative. Over every
framed test its pullback identifies with the corresponding split section group. -/
def TwistedCentralizerStructureStatement : Prop :=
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
    let J := fibreGroup U.adjointAction K.pair.sectionMap
    IsAffineHom J.X.hom ∧ Smooth J.X.hom ∧ IsCommMonObj J.X ∧
      ∀ {T : Over S} (s : ρ.F.obj (op T)) (x : (Over.map f).obj T ⟶ toralBase k p.rootDatum),
        Nonempty ((baseChange x.left).obj (regularCentralizer (adjointAction G) ε) ≅
          (baseChange (A.splitBaseFrame p e s x).left).obj J)

end Langlands.Ngo
