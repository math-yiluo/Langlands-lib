import Langlands.Stabilization.Local.TwistedParameters
import Langlands.Stabilization.Local.TwistedLiftProof
import Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity
import Langlands.Endoscopy.SimultaneousTransfer.StrongDensity
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal
import Langlands.Endoscopy.SimultaneousTransfer.ClassCutoff
import Langlands.Endoscopy.SimultaneousTransfer.AuxiliaryAction

/-! # Recovering clopen compatibility from regular matching -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
open Classical

universe z
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {L : SourceLevi X M} {T : Type z} [TopologicalSpace T]

omit [CharZero F] in
private theorem label_invariant [T2Space T] (Y : StableSpace F) (Q : StableParameter Y.E T)
    (g y : rationalPoints Y.H) :
    Q.value ((rationalTwist Y.θ).conj g y) = Q.value y := by
  obtain ⟨x, rfl⟩ := Y.E.project_surjective y
  have hd := TransitionDensity.dense_regular Y.E.upstairs.isConnectedReductive Y.E.innerUp
  have hc : Continuous (fun w => (rationalTwist Y.θ).conj g (Y.E.project w)) :=
    (continuous_const.mul Y.E.continuous_project).mul continuous_const
  have he := isClosed_eq (Q.continuous.comp hc) (Q.continuous.comp Y.E.continuous_project)
  refine closure_minimal ?_ he (hd x)
  intro w hw
  have hw' := interior_subset hw
  let p : Regular Y.φ := ⟨w, hw'⟩
  exact Q.stable p p (by
    refine ⟨1, ?_⟩
    change 1⁻¹ * _ * rationalPoints.map _ 1 = _
    simp) g

private theorem matching_cut (e : LocalWeightedDatum M (WeilAt F)) (P : OrbitParameter M.α T)
    (Q : StableParameter e.Y.E T)
    (h : ∀ (p : e.pair.N.rows e.Y.E) (i : Regular M.α),
      i.val ∈ e.pair.N.locus e.Y.E p.val → P.value i.val = Q.value (e.Y.E.project p.val.val)) :
    (sourceTests M.d P).Respects (stableTests e.Y.s Q) e.entry.transfer := by
  have hd : e.pair.rows.Determines := e.pair.A.determines M.d e.Y.s _ stableLocal strongDensity
    e.Y.coherent e.Y.tori
  intro V hv x
  obtain ⟨f, rfl⟩ := M.tests.kernel.mkQ_surjective x
  apply hd.eq_of_eval_eq
  intro p
  change e.Y.tests.eval p.val (e.transfer ((sourceTests M.d P).project hv (M.tests.classOf f))) =
    e.Y.tests.eval p.val ((stableTests e.Y.s Q).project hv (e.transfer (M.tests.classOf f)))
  erw [ClopenTests.project_classOf, (stableTests e.Y.s Q).eval_project hv _ p.val,
    e.matchesTests _ p, e.matchesTests _ p]
  split
  · next hp =>
    apply e.pair.row_congr p
    intro i hi
    have hm : (sourceTests M.d P).index i ∈ V := by
      change P.value i.val ∈ V
      rw [h p i hi]
      exact hp
    exact ((sourceTests M.d P).cut_orbital hv f i).trans (ite_eq_left hm)
  · next hp =>
    apply e.pair.row_zero p
    intro i hi
    have hm : (sourceTests M.d P).index i ∉ V :=
      fun hh => hp (show Q.value (e.Y.E.project p.val.val) ∈ V by rw [← h p i hi]; exact hh)
    exact ((sourceTests M.d P).cut_orbital hv f i).trans (ite_eq_right hm)

theorem twistedParameters : TwistedParametersStatement.{z} := by
  intro F _ _ _ _ _ X M L E T _ _ _ P Q hm
  let B : LeviParameters E P := ⟨Q, fun i => label_invariant _ (Q i),
    fun i => matching_cut _ P (Q i) (hm i)⟩
  refine ⟨⟨B, rfl⟩, ?_⟩
  intro S hs δ
  constructor
  · exact fun h => (twistedLift E P B).1 S hs δ h.1 h.2
  · rintro ⟨d, rfl, hd⟩
    have him : LinearMap.range E.transfer = sourceGeom M := E.image
    refine ⟨him.le ⟨d, rfl⟩, ?_⟩
    have he : E.transfer d = ∑ i, (E.levi i).entry.transfer.dualMap (d i).val :=
      weightedFamilySum_apply (fun i => (E.levi i).entry)
        (fun i => stableGeom (E.levi i).Y) (G := M.tests)
        (fun i => (E.levi i).entry.transfer.dualMap) d
    rw [he]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact ((sourceTests M.d P).transpose (stableTests (E.levi i).Y.s (Q i)) hs
      (E.levi i).entry.transfer (B.respects i) ⟨(d i).val, hd i⟩).property

end Langlands.Stabilization.Local.Twisted
