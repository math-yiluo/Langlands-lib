import Langlands.Ngo.Local.CameralComponents
import Langlands.Ngo.Local.CameralLoopQuotientProof
import Langlands.Ngo.Local.CameralNaturalityProof
import Langlands.Ngo.Local.CameralArcProof
import Langlands.GroupScheme.Loop.NormalizedComponentSequenceProof

/-! # The connected model quotient of the cameral root group -/

noncomputable section
universe u v g

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover FppfTorsor

set_option maxHeartbeats 3500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cameralComponentResult {K : Type u} [Field K] [IsAlgClosed K] (D : BasedDatum.{v,u,u})
    (hb : GoodCharacteristic K D.base) (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    [hfin : Module.Finite (PowerSeries K) (cameralAlgebra a)] (ha : a (rootDiscriminant K D.datum) ≠ 0)
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K) (hx : IsCameralLift a x)
    (h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x)
    (G : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))))
    [IsAffine G.toGrp.X.left] [Smooth G.toGrp.X.hom]
    (j : affinePointFunctor G.toGrp ⟶ FixedWeil.pointFunctor (cameralAction a) (characterAction D.datum))
    (hj : IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)) :
    CameralComponentResult.{u,v,g} D a x h G j hj := by
  obtain ⟨hW, hunit⟩ := weylOrderUnit K D.I D.X D.Y D.datum D.base hb
  have hnorm := CameralNormalization.cameralNormalization K D.I D.X D.Y D.datum D.base hb a ha
  have hfree := hnorm.choose_spec.1
  have hrank := hnorm.choose_spec.2.1
  have het := hnorm.choose_spec.2.2.1
  have hN := @normalization (PowerSeries K) (LaurentSeries K) (cameralAlgebra a)
    _ _ _ _ _ _ _ _ hfin hfree het
  have hn := hN.2.2.2.1.1
  have : Module.Finite (PowerSeries K) (normalizedCameral a) := hN.2.2.2.2.1
  have hdim : Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] cameralAlgebra a) =
      Nat.card D.datum.weylGroup := by rw [Module.finrank_baseChange, hrank]
  let π := cameralMonodromy D.datum x h
  let _ : Algebra (PowerSeries K) (monodromyField π) := inferInstance
  let _ : IsScalarTower (PowerSeries K) (LaurentSeries K) (monodromyField π) := inferInstance
  let _ := discResidue K
  obtain ⟨r, s, hr, hs, hfd, hgal, hc, f, hf, hl⟩ := cameralLoopQuotient D hb a ha x hx h
  have hinfo := (cameralSplitting (K := K) (P := D.datum) D.base hb x h).choose_spec.choose_spec
  have hbr := hinfo.2.2 a r hr hn
  have ht := (cameralNaturalityAtPoint.{u,v,g} D hb a hrank hn x h r s hr hs).choose_spec.choose_spec
  obtain ⟨hbij, hsur, hker⟩ := hl G.toGrp j hj
  refine ⟨r, s, hr, hs, hfd, hgal, hdim, hbr.2.1, hinfo.1, hbr.2.2, hc, ht.2.1, ht.2.2.1,
    f, hf, hbij, ?_⟩
  exact @normalizedComponentSequence K _ _ twistedTorsorStatement (cameralAlgebra a)
    D.X _ _ hfin hfree het _ _ _ _ _ hW hunit (cameralAction a) (characterAction D.datum)
    (monodromyField π) _ _ hfd
    (genericBranch (C := cameralAlgebra a) (F := LaurentSeries K) (L := monodromyField π) r)
    hdim hbr.2.1 G _ _ j hj _ _ _ hsur hker

set_option maxHeartbeats 1500000 in
theorem cameralComponents : CameralComponentsStatement.{u,v,g} := by
  intro K _ _ D hb a ha J _ _ e G j
  have hA : IsAffine G.toGrp.X.left := by
    let _ := a.toRingHom.toAlgebra
    change IsAffine (Limits.pullback J.toGrp.X.hom
      (Spec.algebraMap (toralInvariants K D.datum) (PowerSeries K)))
    infer_instance
  have hS : Smooth G.toGrp.X.hom := by
    let _ := a.toRingHom.toAlgebra
    change Smooth (Limits.pullback.snd J.toGrp.X.hom
      (Spec.algebraMap (toralInvariants K D.datum) (PowerSeries K)))
    infer_instance
  have hj := isIso_arcRootComparison (J := J) a e hb ha
  have hfin := (CameralNormalization.cameralNormalization K D.I D.X D.Y D.datum D.base hb a ha).choose
  have hm := cameralMonodromyOfRegularArc K D.I D.X D.Y D.datum D.base hb a ha
  refine ⟨hfin, hA, hS, hj, hm.1, fun x hx => ?_⟩
  have h := (hm.2 x hx).choose
  exact ⟨h, (hm.2 x hx).choose_spec.2.2.1, cameralComponentResult D hb a ha x hx h G j hj⟩

end Langlands.Ngo.Local
