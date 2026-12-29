import Langlands.Stabilization.Local.TwistedStableComparison
import Langlands.Stabilization.Local.TwistedStableChartProof
import Langlands.Stabilization.Local.StableComparisonProof
import Langlands.Stabilization.Local.StableLinkProof
import Langlands.Stabilization.Local.StableVanishingProof
import Langlands.Stabilization.Local.Schwartz.VanishingProof
import Langlands.Stabilization.Local.Schwartz.CuspidalVanishingProof
import Langlands.Stabilization.Local.CompactWeightedProof

/-! # Comparison on the measured compact rows -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open CompactSystem StableSystem MeasuredTree.Construction
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Y : StableSpace F}
  {T : MeasuredTree.{w} Y}

theorem MeasuredTree.Construction.extended_apply (R : T.Construction) (i : T.Node)
    (d : stableGeom Y) : R.extended i d.val = R.base i d :=
  LinearMap.congr_fun (R.base i).exists_extend.choose_spec d

set_option maxHeartbeats 900000 in
private theorem eval_support (R : T.Construction) (i : T.Node) :
    SupportedOnCompact (Conjugators (rationalTwist Y.θ)) (stableSlice Y)
      (fun p f => R.extended i (Y.tests.eval p) f) := by
  let G := T.R i
  obtain ⟨J, _, hu, hs⟩ := (twistedCentralStable.{w} (Y := Y)).2
    G.A G.P G.C G.pres G.desc ⊤
  have he := hu _ (R.evaluates i)
  subst J
  intro f
  obtain ⟨K, hk, hz⟩ := hs f
  refine ⟨K, hk, fun p hp => ?_⟩
  obtain ⟨hm, ho⟩ := (twistedStableHeight Y).2.1 p
  exact (LinearMap.congr_fun (R.extended_apply i ⟨_, hm⟩) f).trans
    (hz ⟨_, hm⟩ _ ho hp)

set_option maxHeartbeats 2400000 in
theorem twistedStableComparison : TwistedStableComparisonStatement.{w} := by
  intro F _ _ _ _ _ Y N B P O ho T R A i h
  obtain @⟨L, ord, bot, top, fin, V, add, modV, Q, θ, hlink,
    E, norm, inner, dim, a, Λ, full, σ, haar, mass, Rep, tr, Dc, Lev, C, addC, modC,
    cst, hv, hr, sep, j, lowest, ev, deep, higher, cusp⟩ := h
  have hfinite (Ω : Set (rationalPoints Y.H)) (hk : IsCompact Ω) :
      ∃ K : Finset (HeightImage Y.θ), ∀ p, O.ht p ∉ K →
        Disjoint (stableSlice Y p) (saturation (Conjugators (rationalTwist Y.θ)) Ω) := by
    rw [ho.2.1]
    exact (twistedStableHeight Y).2.2 Ω hk
  have hc := stableComparison CompactSystem.link stableLink stableSupport Schwartz.vanishingStep
    stableVanishing OrbitalChart.compactClass Schwartz.regularChamber
    R.system O (LinearMap.id : O.almost.Q →ₗ[ℂ] O.almost.Q) (projected A)
    (D := Y.tests) R.extended (stableGeom Y) Y.tests.eval Q θ
    (Conjugators (rationalTwist Y.θ)) (stableSlice Y) σ tr Dc cst
    hlink (fun p => ((twistedStableHeight Y).2.1 p).1) (eval_support R) hfinite
    full hv hr sep i j lowest ev deep higher cusp
  constructor
  · have hθ : R.system.Descends (projected A) i := hc.1
    have he := (R.system.descends_iff (projected A) i).mp hθ
    refine ⟨R.system.stable (projected A) i, he, ?_⟩
    intro U hu
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := R.onto i y
    exact (hu x).trans (he x).symm
  · intro d x
    have hd := hc.2 d.val d.property
    have e : (fun k => R.extended k d.val) = (fun k => R.base k d) :=
      funext (fun k => R.extended_apply k d)
    rw [e] at hd
    rw [row_eval]
    exact (R.system.descends_iff _ i).mp hd x

end Langlands.Stabilization.Local.Twisted
