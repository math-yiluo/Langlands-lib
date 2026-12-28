import Langlands.Ngo.Hitchin.LineArcCentre
import Langlands.Ngo.Hitchin.TorusChartBaseChange
import Langlands.Ngo.Local.CameralNormalization

/-! # Central representatives on geometric discs in a regular torus chart -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Cameral Local Langlands.GroupScheme.IdentityComponent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace RegularTorusChart

/-- Sections over a disc meeting each rational component and taking constant
values on compatible regular test frames. -/
def CentreAt {B : Scheme.{u}} {X : Over B}
    {C T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
    (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X)
    {k : Type u} [Field k] (b : Spec (.of (PowerSeries k)) ⟶ C.left) (w : Spec (.of (PowerSeries k)) ⟶ P.left) : Prop :=
  letI := discResidue k
  let G := (baseChange b).obj J.toGrp
  ∀ [Smooth G.X.hom] [IsAffineHom G.X.hom],
  ∃ sec : (Multiplicative (R.X ⧸ Q R) →* kˣ) → rationalPoints G,
    Function.Surjective (reductionComponent k G ∘ sec) ∧
    ∀ ψ {V : Over C.left} [IsAffine V.left] (i : V ⟶ Over.mk b)
      (r : RegularTorusFrame rs π P V), r.w = i.left ≫ w → ∀ m : R.X,
      H.ev r (i ≫ baseChangeBasePointsEquiv b J.toGrp (sec ψ)) (.ofAdd m) =
        Units.map (i.left ≫ Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k))).appTop.hom.toMonoidHom
          (Units.map (Scheme.ΓSpecIso (.of k)).inv.hom.toMonoidHom
            (ψ (.ofAdd ((Q R).mkQ m))))

/-- The central section property on all geometric discs over the base. -/
def HasDiscCentre {B : Scheme.{u}} {X : Over B}
    {C T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
    (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X) : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (s : Spec (.of k) ⟶ B)
    (b : Spec (.of (PowerSeries k)) ⟶ C.left) (w : Spec (.of (PowerSeries k)) ⟶ P.left),
    (b ≫ C.hom) ≫ X.hom = Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k)) ≫ s →
    w ≫ P.hom = b ≫ C.hom → H.CentreAt R b w

end RegularTorusChart

/-- The line chart has central representatives on geometric discs, and the
property of a chart is preserved by pullback over a commutative square. -/
def DiscCentreChartStatement : Prop :=
  (LineArcCentreStatement.{u,v,w} → CentralFrameEvaluationStatement.{u,v,w,u} →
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
    [IsCommMonObj K.centralizer.X]
    {P : Over S} (s : ρ.F.obj (op P))
    {d : ToralDilation k L.datum} (δ : A.Dilation d) (M : LineBundle S)
    {σ : Dilation ((Over.map A.base.bundle.hom).obj K.centralizer.X)}
    (h : GroupDilation K.centralizer (.ofGm δ.baseAction) σ)
    (_ : GoodCharacteristic k p.base) (_ : K.IsCameralEvaluation E) (he : E.Regular)
    (hd : CameralDilationStatement.{u,v,w,u}) (ht : TwistedTorusChartStatement.{u,v,w,u})
    (hs : ∀ Z : Over S, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (Y : A.Weyl),
    (cameralLineChart (X := Over.mk f) (J := { toGrp := K.centralizer }) s E he δ h hd ht hs Y M).HasDiscCentre L) ∧
  ∀ {B B' : Scheme.{u}} {X : Over B} {X' : Over B'}
    {C T P : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left}
    (R : BasedDatum.{w,u,u}) (H : RegularTorusChart rs π P J R.X)
    [Smooth J.X.hom] [IsAffineHom J.X.hom]
    (q : X'.left ⟶ X.left) (u : B' ⟶ B), q ≫ X.hom = X'.hom ≫ u →
    H.HasDiscCentre R → (H.pullback q).HasDiscCentre R

end Langlands.Ngo.Hitchin
