import Langlands.Ngo.CameralTwistedComparison
import Langlands.Ngo.CameralRegularEvaluation
import Langlands.Ngo.CameralLattice
import Langlands.Ngo.CentralTorsion

/-! # Central values in an outer frame of the Kostant centralizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo
open ToralTwist
attribute [local instance] finite_weylGroup
universe u v w z

/-- In a frame where the underlying element comes from a central torus
point, a normalized cameral evaluation recovers its character values. -/
def TwistedCentralEvaluationStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {X : Type u} [AddCommGroup X] {I : Type w} [Finite I]
    {Y : Type z} [AddCommGroup Y] {P : RootDatum I X Y}
    {e : RootPairing.Equiv p.rootDatum P} {S : Scheme.{u}} {f : S ⟶ Spec (.of k)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* P.Aut}
    {A : ToralTwist f ρ a} {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    (K : KostantPair p e A B V W U χ ε), GoodCharacteristic k p.base →
    ∀ (E : Cameral.Evaluation A K.centralizer), K.IsCameralEvaluation E →
    ∀ {H : Scheme.{u}} {a₀ : H ⟶ S} {c : Over.mk a₀ ⟶ A.base.bundle}
      {W₀ : A.Weyl} (J : CameralTorus W₀ c)
      (d : (baseChange c.left).obj K.centralizer ≅ J.group.toGrp),
      E.MatchesTorus c J d →
      ∀ {L : Type u} [Field L] [Algebra k L] (b : Spec (.of L) ⟶ H)
        (s : ρ.F.obj (op ((Over.map a₀).obj (Over.mk b)))) (x : LiftOver c (Over.mk b))
        (C : J.LatticeChart b s x)
        (y : Over.mk b ⟶ ((baseChange c.left).obj K.centralizer).X),
        let v := (baseChangeBasePointsEquiv b J.group.toGrp).symm (y ≫ d.hom.hom.hom)
        let z := baseChangePointsEquiv c.left K.centralizer (Over.mk b) y
        (∀ m, chartValue C.char v m = Units.map (Scheme.ΓSpecIso (.of L)).hom.hom.toMonoidHom
          (E.eval (Cameral.Frame.ofLift s x) z (.ofAdd m))) ∧
        ((b ≫ a₀) ≫ f = Spec.algebraMap k L →
        ∀ (t : Lie.AffinePoints p.torus.toGrp L),
          t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ →
          ((B.splitGroupFrame s).symm (K.groupElement (c := parameter c (Over.mk b)) z)).left =
            (t ≫ p.inclusion.hom.hom).left →
          (∀ m, chartValue C.char v (e.weightEquiv m) = SplitCharacterPoint.value m t) ∧
          ∀ j, chartValue C.char v (P.root j) = 1)

end Langlands.Ngo
