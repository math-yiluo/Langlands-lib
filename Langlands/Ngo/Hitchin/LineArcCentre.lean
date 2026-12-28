import Langlands.Ngo.Hitchin.TwistedTorusEvaluation
import Langlands.Ngo.Local.TwistedArcCentre
import Langlands.Ngo.CentralFrameEvaluation

/-! # Central representatives for the line twist over an arc -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Cameral Local
set_option autoImplicit false

set_option maxHeartbeats 900000 in
/-- A single family meets all rational components after reduction and gives the prescribed
characters on every affine test with a compatible outer lift. -/
def LineArcCentreStatement : Prop :=
  CentralFrameEvaluationStatement.{u,v,w,u} →
  TwistedArcCentreStatement.{u,v,w} → GeometricArcCentreStatement.{u,w} →
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {p : SplitPinning G}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ vectorScheme G}
    {L : BasedDatum.{w,u,u}} {e : RootPairing.Equiv p.rootDatum L.datum}
    {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)} {D : Type v} [Group D]
    {ρ : EtaleRightTorsor S D} {a : D →* L.datum.Aut} {A : ToralTwist f ρ a}
    {β : D →* p.basedRootDatumAut}
    {B : TwistedGroup ρ (((GroupScheme.baseChange f).mapAut G).comp
      (p.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {W : RelativeVector ((GroupScheme.baseChange f).obj G)}
    {U : RelativeVector B.bundle}
    (K : ToralTwist.KostantPair p e A B V W U χ ε)
    {E : Evaluation A K.centralizer}
    {R F : Type u} [CommRing R] [Field F] [IsCommMonObj K.centralizer.X]
    {P : Over S} (s : ρ.F.obj (op P))
    {d : ToralDilation k L.datum} (δ : A.Dilation d) (M : LineBundle S)
    {σ : Dilation ((Over.map A.base.bundle.hom).obj K.centralizer.X)}
    (h : GroupDilation K.centralizer (.ofGm δ.baseAction) σ)
    [Algebra k F] [Algebra R F] [IsAlgClosed F],
    GoodCharacteristic k p.base → K.IsCameralEvaluation E →
  ∀ (b : Spec (.of R) ⟶ (δ.twistedBase M).left)
    (z : LineFrame M ((Over.map (δ.twistedBase M).hom).obj (Over.mk b)))
    (w : (Over.map (δ.twistedBase M).hom).obj (Over.mk b) ⟶ P)
    (l : Spec (.of R) ⟶ Spec (.of F)),
    (b ≫ (δ.twistedBase M).hom) ≫ f = l ≫ Spec.algebraMap k F →
    Spec.algebraMap R F ≫ l = 𝟙 _ →
    let Ld := scalarTwist σ M
    let Qd := scalarTwist (Dilation.ofGm δ.baseAction) M
    let J := (baseChange b).obj (h.group Ld Qd)
    ∀ [Smooth J.X.hom] [IsAffineHom J.X.hom],
    ∃ sec : (Multiplicative (L.X ⧸ Q L) →* Fˣ) → rationalPoints J,
      Function.Surjective (reductionComponent F J ∘ sec) ∧
      ∀ ψ {T : Over (δ.twistedBase M).left} [IsAffine T.left] (i : T ⟶ Over.mk b)
        (r : RegularTorusFrame (X := Over.mk f) ⊤ (δ.twistedCover M) P T)
        (_ : r.w = i.left ≫ w.left) (m : L.X),
        framedTop (X := Over.mk f) (J := { toGrp := K.centralizer }) s δ M E h r
          (z.restrict ((Over.map (δ.twistedBase M).hom).map i))
          (i ≫ baseChangeBasePointsEquiv b (h.group Ld Qd) (sec ψ)) (.ofAdd m) =
          Units.map (i.left ≫ l).appTop.hom.toMonoidHom
            (Units.map (Scheme.ΓSpecIso (.of F)).inv.hom.toMonoidHom
              (ψ (.ofAdd ((Q L).mkQ m))))

end Langlands.Ngo.Hitchin
