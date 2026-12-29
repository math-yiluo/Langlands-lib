import Langlands.Ngo.Hitchin.KostantGeometricProduct
import Langlands.Ngo.Hitchin.TwistedPicardStrata

/-! # Picard component formulas for the line-twisted Kostant centralizer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj
universe u v w e

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

/-- The normalized cameral evaluation exists, and every such regular evaluation
on the Kostant centralizer gives the two marked formulas on geometric curves
for the twisted group and its relative identity component. -/
def KostantPicardFormulasStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] (X₀ : Over (Spec (.of k₀))) (D : LineBundle X₀.left)
    {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    (R : RootDatum I M N) [R.IsReduced]
    {G : GroupScheme (Spec (.of k₀))} [IsAffineHom G.X.hom] (pin : SplitPinning G)
    (eR : RootPairing.Equiv pin.rootDatum R), GoodCharacteristic k₀ pin.base →
  ∀ {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X₀.left Θ}
    {α : Θ →* R.Aut} {β : Θ →* pin.basedRootDatumAut},
    (∀ d x, eR.weightEquiv ((β d).val.weightEquiv x) = (α d).weightEquiv (eR.weightEquiv x)) →
  ∀ {U : ToralTwist X₀.hom τ α}
    {B : TwistedGroup τ (((GroupScheme.baseChange X₀.hom).mapAut G).comp
      (pin.basedRootDatumAutLift.comp β))}
    {V : RelativeVector G} {V' : RelativeVector ((GroupScheme.baseChange X₀.hom).obj G)}
    {V'' : RelativeVector B.bundle}
    {χ : vectorScheme G ⟶ toralBase k₀ pin.rootDatum}
    {ε : toralBase k₀ pin.rootDatum ⟶ vectorScheme G}
    (K : ToralTwist.KostantPair pin eR U B V V' V'' χ ε)
    {j : (GroupScheme.baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
      universalCentralizer (adjointAction G)} (C : K.Centralizer j),
    (∃ ev : Cameral.Evaluation U K.centralizer, K.IsCameralEvaluation ev ∧ ev.IsRoot ∧ ev.Regular) ∧
    ∀ (ev : Cameral.Evaluation U K.centralizer), K.IsCameralEvaluation ev →
    ∀ (he : ev.Regular) (W : U.Weyl) (P₀ : Over X₀.left)
      [IsFinite P₀.hom] [Etale P₀.hom] [Surjective P₀.hom] (s : τ.F.obj (op P₀))
      (hs : ∀ Z : Over X₀.left, Function.Bijective fun t : Z ⟶ P₀ => τ.F.map t.op s),
      let E := C.base
      let hc := StabilizerEvaluation.groupDilation C.scaling_spec
      let J₀ := C.lineGroup D
      let H₀ : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P₀ J₀ M :=
        cameralLineChart (J := C.J) s ev he E hc cameralDilation twistedTorusChart hs W D
      letI : Smooth J₀.X.hom := C.lineGroup_smooth D
      ∀ (k : Type u) [Field k] (b : Spec (.of k) ⟶ Spec (.of k₀)) (X : Over (Spec (.of k)))
        [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
        (q : X.left ⟶ X₀.left), q ≫ X₀.hom = X.hom ≫ b →
        let p := pullback.fst (E.twistedBase D).hom q
        let J := (CommGroupScheme.baseChange p).obj J₀
        letI : Smooth J.X.hom := inferInstanceAs (Smooth (pullback.snd J₀.X.hom p))
        let H := H₀.pullback q
        let π := (Over.pullback q).map (E.twistedCover D)
        let σ := Lie.pullAction q (W.twistedAction E D)
        let Z := (W.deckSections s hs).pullback q
        ∃ hπ : σ.IsInvariant π, H.RespectsDeck α Z σ hπ ∧
          ∀ (J' : CommGroupScheme (pullback (E.twistedBase D).hom q)) [Smooth J'.X.hom]
            (i : J' ⟶ J), IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) →
            (∃! H', CompatibleTorusCharts i H' H) ∧
            ∀ H', CompatibleTorusCharts i H' H → ∀ (L : Type e) [Field L] [IsAlgClosed L],
              SplitPicardFormulas X R H Z σ hπ H' (cameralRepresentation α)
                (cameralReflectionSubgroup α (K := L))

end Langlands.Ngo.Hitchin
