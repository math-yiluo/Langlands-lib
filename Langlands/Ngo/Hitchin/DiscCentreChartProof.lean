import Langlands.Ngo.Hitchin.LineArcCentre
import Langlands.Ngo.Hitchin.DiscCentrePullback

/-! # Central sections on discs of the regular line chart -/

noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry Opposite Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open scoped CategoryTheory.MonObj HenselianComponents

namespace Langlands.Ngo.Hitchin
open Cameral Local
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

private def discFrame {S : Scheme.{u}} (M : LineBundle S) {k : Type u} [Field k]
    (g : Spec (.of (PowerSeries k)) ⟶ S) : LineFrame M (Over.mk g) := by
  let y := g (IsLocalRing.closedPoint (PowerSeries k))
  refine rangeFrame (X := Over.mk (𝟙 S)) M y ?_
  rintro _ ⟨x, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint (R := PowerSeries k) x).map g.continuous).mem_open
    (M.trivializingOpen y).isOpen (M.mem_trivializingOpen y)

private theorem retractDisc (k : Type u) [Field k] :
    letI := discResidue k
    Spec.algebraMap (PowerSeries k) k ≫
      Spec.map (CommRingCat.ofHom (PowerSeries.C : k →+* PowerSeries k)) = 𝟙 _ := by
  rw [Spec.algebraMap, ← Spec.map_comp, ← Spec.map_id]
  congr 1

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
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

/-- Apply the arc formula in a line frame over the entire disc, then restrict
its character calculation to regular torus frames. -/
lemma lineDiscCentre (hc : LineArcCentreStatement.{u,v,w})
    (hf : CentralFrameEvaluationStatement.{u,v,w,u}) (ha : TwistedArcCentreStatement.{u,v,w})
    (hg : GeometricArcCentreStatement.{u,w}) (hgood : GoodCharacteristic k p.base)
    (hn : K.IsCameralEvaluation E) (he : E.Regular)
    (hd : CameralDilationStatement.{u,v,w,u}) (ht : TwistedTorusChartStatement.{u,v,w,u})
    (hs : ∀ Z : Over S, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (Y : A.Weyl) :
    (cameralLineChart (X := Over.mk f) (J := { toGrp := K.centralizer }) s E he δ h hd ht hs Y M).HasDiscCentre L := by
  intro F _ _ u b w hb hw
  let := discResidue F
  let : Algebra k F := (Spec.preimage u).hom.toAlgebra
  have hu : Spec.algebraMap k F = u := Spec.map_preimage u
  let z := discFrame M (b ≫ (δ.twistedBase M).hom)
  let l := Spec.map (CommRingCat.ofHom (PowerSeries.C : F →+* PowerSeries F))
  let j : (Over.map (δ.twistedBase M).hom).obj (Over.mk b) ⟶ P := Over.homMk w hw
  intro hsm haf
  obtain ⟨sec, hsec, hv⟩ := hc hf ha hg K (E := E) s δ M h hgood hn b z j l
    (by rw [hu]; exact hb) (retractDisc F)
  refine ⟨sec, hsec, ?_⟩
  intro ψ T _ i r hr m
  rw [← framedTop_widen (X := Over.mk f) (J := { toGrp := K.centralizer }) s δ M E h he hd ht hs Y r
    (z.restrict ((Over.map (δ.twistedBase M).hom).map i))]
  exact hv ψ i r.widen hr m

/-- The line chart has central representatives on geometric discs. Independently,
the disc property of a chart with smooth affine group is stable under change of base. -/
theorem discCentreChart : DiscCentreChartStatement.{u,v,w} := by
  constructor
  · intro hc hf ha hg k _ G _ p χ ε L e S f D _ ρ a A β B V W U K E _ P s d δ M σ h hgood hn he hd ht hs Y
    exact lineDiscCentre K s δ M h hc hf ha hg hgood hn he hd ht hs Y
  · intro B B' X X' C T P rs π J R H _ _ q u hu hc
    exact H.hasDiscCentre_pullback R q u hu hc

end Langlands.Ngo.Hitchin
