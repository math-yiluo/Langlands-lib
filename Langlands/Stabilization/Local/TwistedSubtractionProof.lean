import Langlands.Stabilization.Local.TwistedSubtraction
import Langlands.Stabilization.Local.TwistedCentralStableProof
import Langlands.Stabilization.Local.TwistedCentralTransferProof
import Langlands.Stabilization.Local.StableThetaProof
import Langlands.Stabilization.Local.StableSupportProof

/-! # Existence and uniqueness of the measured tree construction -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted CompactSystem
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}

private theorem dual_apply {I : Type} {A B : I → Tests.{0,0}}
    {W : Type} [Group W] [TopologicalSpace W] (S : StableSystem.{0,0,0,0,0} A B W)
    {V : Type} [AddCommGroup V] [Module ℂ V] (c : ∀ i, V →ₗ[ℂ] Dist (A i))
    (d : V) (i : I) (x : (A i).Q) :
    S.subtract (fun j => (c j).flip) i x d = S.subtract (fun j => c j d) i x := by
  induction i using (measure S.dim).wf.induction with
  | h i ih =>
    rw [S.subtract_apply, S.subtract_apply]
    simp only [LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.flip_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    exact congrArg (S.coeff i s • ·) (ih _ (S.smaller i s)
      (S.lift (S.child i s) (S.transfer i s x)))

namespace MeasuredTree
variable {T : MeasuredTree.{w} Y}

private theorem same (R R' : T.Construction) (hπ : R.π = R'.π)
    (ht : R.tr = R'.tr) (hb : R.base = R'.base) : R = R' := by
  cases R
  cases R'
  cases hπ
  cases ht
  cases hb
  rfl

theorem Construction.row_eval (R : T.Construction) (d : stableGeom Y) (i : T.Node) :
    R.row i d = R.system.stable (fun j => R.base j d) i := by
  apply LinearMap.ext
  intro x
  exact dual_apply R.system R.base d i (R.system.lift i x)

private abbrev Carrier (Y : StableSpace F) :=
  {p : stableGeom Y × Set (rationalPoints Y.H) // StableSupport Y p.1 p.2}

set_option maxHeartbeats 1200000 in
private theorem base_result (G : MeasuredNode.{w} Y) :
    ∃ J : stableGeom Y →ₗ[ℂ] Dist (auxOrdinary G.target), G.A.Evaluates G.P G.C ⊤ J ∧
      (∀ J', G.A.Evaluates G.P G.C ⊤ J' → J' = J) ∧
      SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (fun d : Carrier Y => d.val.2)
        (fun d f => J d.val.1 f) := by
  obtain ⟨J, he, hu, hs⟩ := (twistedCentralStable.{w} (Y := Y)).2
    G.A G.P G.C G.pres G.desc ⊤
  refine ⟨J, he, hu, fun f => ?_⟩
  obtain ⟨K, hk, hz⟩ := hs f
  exact ⟨K, hk, fun d => hz _ _ d.property⟩

set_option maxHeartbeats 1200000 in
private theorem supports (R : T.Construction) (i : T.Node) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (fun d : Carrier Y => d.val.2)
      (fun d f => R.raw d.val.1 i f) ∧
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (fun d : Carrier Y => d.val.2)
      (fun d f => R.row i d.val.1 f) := by
  have hb (j : T.Node) : SupportedOnCompact (Conjugators (rationalTwist Y.θ))
      (fun d : Carrier Y => d.val.2) (fun d f => R.base j d.val.1 f) := by
    obtain ⟨J, _, hu, hs⟩ := base_result (T.R j)
    have eq := hu _ (R.evaluates j)
    subst J
    exact hs
  have h := StableSystem.stableSupport R.system (Conjugators (rationalTwist Y.θ))
    (fun d : Carrier Y => d.val.2) (fun d j => R.base j d.val.1) hb i
  refine ⟨h.1, fun f => ?_⟩
  obtain ⟨K, hk, hz⟩ := h.2 f
  refine ⟨K, hk, fun d hd => ?_⟩
  change R.row i d.val.1 f = 0
  rw [Construction.row_eval]
  exact hz d hd

end MeasuredTree

set_option maxHeartbeats 2000000 in
theorem twistedSubtraction : TwistedSubtractionStatement.{w} := by
  intro F _ _ _ _ _ Y T
  have hp (i : T.Node) := (twistedCentralStable.{w} (Y := (T.R i).target)).1
  have ht (i : T.Node) (s : (T.R i).E.K) := twistedCentralTransfer (T.matchAt i s)
  have hb (i : T.Node) := MeasuredTree.base_result (T.R i)
  let R : T.Construction :=
    { π := fun i => (hp i).choose
      onto := fun i => (hp i).choose_spec.1
      quotient := fun i => (hp i).choose_spec.2
      tr := fun i s => (ht i s).2.1.exists.choose
      isTransfer := fun i s => (ht i s).2.1.exists.choose_spec
      averages := fun i s => ((ht i s).2.2 _).mp (ht i s).2.1.exists.choose_spec
      base := fun i => (hb i).choose
      evaluates := fun i => (hb i).choose_spec.1 }
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro R'
    apply MeasuredTree.same
    · funext i
      apply LinearMap.ext
      intro x
      obtain ⟨u, rfl⟩ := (T.ordinary i).kernel.mkQ_surjective x
      exact (R'.quotient i u).trans (R.quotient i u).symm
    · funext i s
      exact (ht i s).2.1.unique (R'.isTransfer i s) (R.isTransfer i s)
    · funext i
      exact (hb i).choose_spec.2.1 _ (R'.evaluates i)
  · intro d i x
    simp only [MeasuredTree.Construction.row_eval]
    exact R.system.subtract_apply (fun j => R.base j d) i x
  · intro d r
    simp only [MeasuredTree.Construction.row_eval]
    exact R.system.formula_iff (fun i => R.base i d) r
  · intro i
    have hs := MeasuredTree.supports R i
    constructor
    · intro f
      obtain ⟨K, hk, hz⟩ := hs.1 f
      exact ⟨K, hk, fun d O hd => hz ⟨(d, O), hd⟩⟩
    · intro f
      obtain ⟨K, hk, hz⟩ := hs.2 f
      exact ⟨K, hk, fun d O hd => hz ⟨(d, O), hd⟩⟩

end Langlands.Stabilization.Local.Twisted
