import Langlands.Ngo.CameralTwistedComparison

/-! # Central values of a twisted cameral evaluation -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo
open ToralTwist Cameral

/-- A central element in an affine frame is evaluated by its ordinary split characters. -/
def CentralFrameEvaluationStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    {X : Type u} [AddCommGroup X] {I : Type w} [Finite I] {Y : Type z} [AddCommGroup Y]
    {P : RootDatum I X Y} {e : RootPairing.Equiv p.rootDatum P}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* P.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle} {T : Over S}
    (K : KostantPair p e A B V W U χ ε)
    {E : Evaluation A K.centralizer} {c : T ⟶ A.base.bundle},
    GoodCharacteristic k p.base → K.IsCameralEvaluation E →
    ∀ [IsAffine T.left] (r : Frame A (.id ρ) c)
      (y : Over.mk c.left ⟶ K.centralizer.X) (t : (Over.map f).obj T ⟶ p.torus.X),
      t ≫ p.inclusion.hom.hom ∈ (center G).carrier _ →
      (B.splitGroupFrame r.s).symm (K.groupElement y) = t ≫ p.inclusion.hom.hom →
      ∀ m : characterLattice p.torus,
        E.eval r y (.ofAdd (e.weightEquiv m)) =
          Gm.pointsEquiv _ _ (t ≫ (CommGroupScheme.groupHom m).hom.hom)

end Langlands.Ngo
