import Langlands.Ngo.TwistedKostantSquare
import Langlands.Ngo.TwistedRegularOrbit
import Langlands.GroupScheme.StabilizerScaling
import Langlands.GroupScheme.SectionScalingPoints

/-! # Dilation of centralizers on pinned outer forms -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.ActionStabilizer.Scaling
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo

/-- The induced actions on the two centralizers, with the square action
on the section group computed by the principal cocharacter. -/
def TwistedCentralizerDilationStatement : Prop :=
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
    (K : ToralTwist.KostantPair p e A B V W U χ ε)
    {δ : ToralDilation k P} (E : A.Dilation δ) (L : B.LieDilation V W U) (C : B.Principal p),
    let b := U.adjointAction
    let c := K.pair.characteristic
    let u := K.pair.sectionMap
    (∃! a : SchemeAction (Gm S).toGrp (stab b), IsStabilizerScaling b L.action a) ∧
    (∀ {T : Over S} (t : T ⟶ (Gm S).X) (x : T ⟶ U.X) (z : T.left),
      topologicalKrullDim ((stabProj b).left.fiber ((L.action.act t x).left z)) =
        topologicalKrullDim ((stabProj b).left.fiber (x.left z))) ∧
    L.action.IsInvariantOpen K.regular ∧ L.action.IsInvariantOpen K.regularSemisimple ∧
    ∃! r : (baseChange c.left).obj (fibreGroup b u) ⟶ stabilizerGroup b,
      IsSectionExtension b c u K.regular r ∧
      (∃! σ : SchemeAction (Gm S).toGrp (total b u), IsSectionScaling b c u r L.action E.baseAction σ) ∧
      ∀ σ, IsSectionScaling b c u r L.action E.baseAction σ →
        ∀ {T : Over S} (t : T ⟶ (Gm S).X) (j : T ⟶ total b u),
          let g := t ≫ C.cocharacter.hom.hom
          incl (σ.act (t ^ 2) j) = g * incl j * g⁻¹

end Langlands.Ngo
