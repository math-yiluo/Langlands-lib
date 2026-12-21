import Langlands.Covering.KazhdanPatterson.KPTraceRealPolarSmooth
import Langlands.Covering.KazhdanPatterson.KPTraceSpinSmooth
import Langlands.Covering.KazhdanPatterson.KPTraceSpinTest
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth local matrix formulas for real spin tests -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Filter _root_.Topology KPArchRadial
open scoped Matrix.Norms.Operator ContDiff CompactlySupported
variable {m : ℕ} {G : Type} [Group G] [TopologicalSpace G]
local notation "M" => Matrix (Fin m) (Fin m) ℝ
local notation "MC" => Matrix (Fin m) (Fin m) ℂ
local notation "GL" => Langlands.GeneralLinear m ℝ

/-- A test given locally by smooth functions of the entries of the projection. -/
def SmoothOnRealCover (p : G →* GL) (f : G → ℂ) : Prop :=
  ∀ g, ∃ F : M → ℂ, ContDiff ℝ ∞ F ∧ ∀ᶠ h in 𝓝 g, f h = F (p h).val

theorem smoothOnRealCover_of_plots {p : G →* GL} (hp : IsLocalHomeomorph p)
    {f : G → ℂ} (hf : ∀ (γ : M → G) (x : M), ContinuousAt γ x →
      ContDiffAt ℝ ∞ (fun t => (p (γ t)).val) x → ContDiffAt ℝ ∞ (fun t => f (γ t)) x) :
    SmoothOnRealCover p f := by
  intro g
  have hq : IsLocalHomeomorph (fun y => (p y).val) :=
    Units.isOpenEmbedding_val.isLocalHomeomorph.comp hp
  obtain ⟨e,hg,he⟩ := hq g
  have hd (x : M) (hx : x ∈ e.target) : ContDiffAt ℝ ∞ (f ∘ e.symm) x := by
    refine hf e.symm x (e.symm.continuousAt hx) (contDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [e.open_target.mem_nhds hx] with t ht
    exact (congrFun he (e.symm t)).trans (e.right_inv ht)
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp e.open_target _ (e.map_source hg)
  let b : ContDiffBump (e g) := ⟨ε/4, ε/2, by positivity, by linarith⟩
  refine ⟨fun x => b x • f (e.symm x), contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · by_cases hx : x ∈ e.target
    · exact b.contDiff.contDiffAt.smul (hd x hx)
    have h : x ∉ tsupport b := by
      rw [b.tsupport_eq]
      exact mt (fun h => hs (Metric.closedBall_subset_ball (show b.rOut < ε by
        change ε/2 < ε; linarith) h)) hx
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport b).isOpen_compl.mem_nhds h] with y hy
    exact (congrArg (· • f (e.symm y)) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul _ _)
  · filter_upwards [e.open_source.mem_nhds hg, (e.continuousAt hg).eventually b.eventuallyEq_one]
      with y hy hby
    rw [show (p y).val = e y from congrFun he y, e.left_inv hy, show b (e y) = 1 from hby, one_smul]

theorem contDiff_complexifyRealMatrix :
    ContDiff ℝ ∞ (fun A : M => (A.map Complex.ofReal : MC)) :=
  (Complex.ofRealCLM.toLinearMap.mapMatrix : M →ₗ[ℝ] MC).toContinuousLinearMap.contDiff

namespace RealSpinCover
variable [IsTopologicalGroup G] [T2Space G] (C : RealSpinCover m G)

theorem contDiffAt_coefficient {γ : M → G} {x : M} (hc : ContinuousAt γ x)
    (hd : ContDiffAt ℝ ∞ (fun t => (C.proj (γ t)).val) x) :
    ContDiffAt ℝ ∞ (fun t => C.coefficient (γ t)) x := by
  by_cases hx : γ x ∈ C.positive
  · have hp : ∀ᶠ t in 𝓝 x, γ t ∈ C.positive := hc.eventually (C.isOpen_positive.mem_nhds hx)
    have hs : ContinuousAt (fun t => C.spin (γ t)) x := by
      apply (C.continuous_j.isClosedEmbedding C.injective_j).isEmbedding.isInducing.continuousAt_iff.mpr
      apply ((C.continuous_polarLift C.covering).continuousAt.comp hc).congr
      filter_upwards [hp] with t ht using (C.j_spin ht).symm
    have hr : SmoothRotationAt (fun t => C.spin (γ t)) x := by
      intro i j
      have h := (contDiffAt_realPolar (C.proj (γ x)).isUnit).comp x hd
      apply ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.contDiff.contDiffAt.comp x h).congr_of_eventuallyEq
      filter_upwards [hp] with t ht using congrArg (fun A : M => A i j) (C.proj_spin ht)
    apply (hr.trace hs).congr_of_eventuallyEq
    filter_upwards [hp] with t ht using C.coefficient_of_mem ht
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have ho := (C.positive.isClosed_of_isOpen C.isOpen_positive).isOpen_compl
    filter_upwards [hc.eventually (ho.mem_nhds hx)] with t ht using C.coefficient_of_notMem ht

theorem smoothOnRealCover_test (R : ℝ) :
    SmoothOnRealCover C.proj (C.test (realTarget m R)) := by
  apply smoothOnRealCover_of_plots C.covering.isLocalHomeomorph
  intro γ x hc hd
  have ht := (contDiff_radialCutoff m one_pos R).contDiffAt.comp x
    (contDiff_complexifyRealMatrix.contDiffAt.comp x hd)
  exact (C.contDiffAt_coefficient hc hd).smul ht

end RealSpinCover
end Langlands.KazhdanPatterson
