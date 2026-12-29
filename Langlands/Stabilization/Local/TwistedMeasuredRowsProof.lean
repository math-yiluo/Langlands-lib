import Langlands.Stabilization.Local.TwistedMeasuredRows
import Langlands.Stabilization.Local.TwistedStableComparisonProof

/-! # Evaluation, uniqueness and compact bounds for the measured ambient sum -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y Z : StableSpace F}

private theorem root_rows {L : TargetLevi Z Y} (B : MeasuredTarget.{w} L) :
    ∃ J : stableGeom Y →ₗ[ℂ] Dist Z.tests, B.Evaluates J ∧
      (∀ J', B.Evaluates J' → J' = J) ∧
      ∀ f, ∃ Ω : Set (rationalPoints Y.H), IsCompact Ω ∧
        ∀ d O, StableSupport Y d O →
          Disjoint O (saturation (Conjugators (rationalTwist Y.θ)) Ω) → J d f = 0 := by
  obtain ⟨T, i, h, _, P, O, hO, A, hc⟩ := B
  subst Z
  obtain ⟨R, hu, _, _, hs⟩ := twistedSubtraction T
  have hr := (twistedStableComparison P O hO R A i (hc R i).some).2
  refine ⟨R.row i, ?_, ?_, (hs i).2⟩
  · intro R' d x
    have he := hu R'
    subst R'
    exact hr d x
  · intro J' hj
    apply LinearMap.ext
    intro d
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := R.onto i y
    exact (hj R d x).trans (hr d x).symm

set_option maxHeartbeats 1800000 in
theorem twistedMeasuredRows : TwistedMeasuredRowsStatement.{w} := by
  intro F _ _ _ _ _ X M e A B
  choose J hJ hu hs using fun j => root_rows (B j)
  have eq (d : stableGeom e.Y) (f : X.tests.Q) : A.individual J d.val f =
      ∑ j, ((matrixCenterIndex e.datum : ℂ) / (matrixCenterIndex (A.E.entry j).datum : ℂ)) *
        J j d ((A.E.entry j).transfer f) := by
    unfold AmbientTransfers.individual endoscopicWeighted
    erw [LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    have he : (J j).exists_extend.choose d.val = J j d :=
      LinearMap.congr_fun (J j).exists_extend.choose_spec d
    change endoscopicFactor (A.E.entry j).datum.IsElliptic _ _ *
      (J j).exists_extend.choose d.val ((A.E.entry j).transfer f) = _
    erw [he, endoscopicFactor, ite_eq_left (A.E.elliptic j)]
    rfl
  refine ⟨J, hJ, fun J' hh => funext (fun j => hu j _ (hh j)), hs, eq, ?_⟩
  intro f
  choose Ω hΩ hv using fun j => hs j ((A.E.entry j).transfer f)
  refine ⟨⋃ j, Ω j, isCompact_iUnion hΩ, fun d O hd ho => ?_⟩
  rw [eq]
  refine Finset.sum_eq_zero fun j _ => ?_
  apply mul_eq_zero_of_right
  apply hv j d O hd
  refine Set.disjoint_left.mpr ?_
  rintro z hz ⟨x, a, ha, he⟩
  exact Set.disjoint_left.mp ho hz ⟨x, a, Set.mem_iUnion.mpr ⟨j, ha⟩, he⟩

end Langlands.Stabilization.Local.Twisted
