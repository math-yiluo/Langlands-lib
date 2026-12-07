import Langlands.Representation.Archimedean.HarishChandraRegularSet
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Central covariance of regular trace representatives -/

noncomputable section

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- Left translation of a test function by pullback along multiplication by `z⁻¹`. -/
def leftTranslateManifoldTest (z : G) (f : ManifoldTestFunction I G) :
    ManifoldTestFunction I G := by
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact ⟨fun x => (f : G → ℂ) (z⁻¹ * x),
    f.contMDiff.comp (contMDiff_const.mul contMDiff_id),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z⁻¹)⟩

@[simp]
theorem leftTranslateManifoldTest_apply (z : G) (f : ManifoldTestFunction I G) (x : G) :
    (leftTranslateManifoldTest I z f : G → ℂ) x = (f : G → ℂ) (z⁻¹ * x) :=
  rfl

namespace IrreducibleUnitaryHilbertRepresentation

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K) (μ : Measure G) [μ.IsHaarMeasure]

/-- The integrated action of a left translate is the original action followed by `π(z)`. -/
theorem integratedAction_leftTranslate (z : G) (f : ManifoldTestFunction I G) :
    π.integratedAction I μ (leftTranslateManifoldTest I z f) =
      (π.action z).comp (π.integratedAction I μ f) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  ext v
  have hv : Continuous (fun x : G => π.action x v) :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun x => (f : G → ℂ) x • π.action x v) μ :=
    (f.contMDiff.continuous.smul hv).integrable_of_hasCompactSupport f.hasCompactSupport.smul_right
  simp only [ContinuousLinearMap.comp_apply, integratedAction_apply, leftTranslateManifoldTest_apply]
  calc
    (∫ x, (f : G → ℂ) (z⁻¹ * x) • π.action x v ∂μ) =
        ∫ x, (f : G → ℂ) (z⁻¹ * (z * x)) • π.action (z * x) v ∂μ :=
      (integral_mul_left_eq_self (fun x => (f : G → ℂ) (z⁻¹ * x) • π.action x v) z).symm
    _ = ∫ x, π.action z ((f : G → ℂ) x • π.action x v) ∂μ := by
      simp only [inv_mul_cancel_left, map_mul, mul_apply_eq_comp, map_smul]
    _ = _ := (π.action z).integral_comp_comm hi

/-- A locally integrable trace representative that is continuous on the regular locus
has the central covariance there. -/
theorem regularTraceRepresentative_center_mul {Θ : G → ℂ}
    (hΘ : LocallyIntegrable Θ μ) (hc : ContinuousOn Θ {g | IsHarishChandraRegular I g})
    (htrace : ∀ f : ManifoldTestFunction I G,
      IsTraceClass (π.integratedAction I μ f) ∧
      operatorTrace (π.integratedAction I μ f) = ∫ x, (f : G → ℂ) x * Θ x ∂μ)
    (z : Subgroup.center G) (c : ℂ) (hz : ∀ v : π.Space, π.action z v = c • v)
    (g : G) (hg : IsHarishChandraRegular I g) :
    Θ ((z : G) * g) = c * Θ g := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let _ : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  have hl (f : ManifoldTestFunction I G) :
      (∫ x, (f : G → ℂ) x * Θ ((z : G) * x) ∂μ) =
        ∫ x, (f : G → ℂ) x * (c * Θ x) ∂μ := by
    let fz := leftTranslateManifoldTest I (z : G) f
    have hπ : π.integratedAction I μ fz = c • π.integratedAction I μ f := by
      rw [integratedAction_leftTranslate I π μ]
      ext v
      exact hz _
    calc
      _ = ∫ x, (fz : G → ℂ) x * Θ x ∂μ := by
        simpa only [fz, leftTranslateManifoldTest_apply, inv_mul_cancel_left] using
          integral_mul_left_eq_self (μ := μ) (fun x => (fz : G → ℂ) x * Θ x) (z : G)
      _ = operatorTrace (π.integratedAction I μ fz) := (htrace fz).2.symm
      _ = c * operatorTrace (π.integratedAction I μ f) := by
        rw [hπ, operatorTrace_smul c _ (htrace f).1]
      _ = _ := by
        rw [(htrace f).2]
        change c • (∫ x, (f : G → ℂ) x * Θ x ∂μ) = _
        rw [← integral_smul]
        simp only [smul_eq_mul, mul_left_comm]
  have hleft : LocallyIntegrable (fun x => Θ ((z : G) * x)) μ := by
    apply (locallyIntegrable_map_homeomorph (Homeomorph.mulLeft (z : G))).mp
    change LocallyIntegrable Θ (Measure.map (fun x => (z : G) * x) μ)
    rwa [(measurePreserving_mul_left μ (z : G)).map_eq]
  have hae : (fun x => Θ ((z : G) * x)) =ᵐ[μ] fun x => c * Θ x := by
    refine ae_eq_of_integral_contMDiff_smul_eq I hleft (hΘ.smul c) ?_
    intro f hf hs
    let fℂ : ManifoldTestFunction I G :=
      ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
        hs.comp_left Complex.ofReal_zero⟩
    simpa only [fℂ, Complex.real_smul] using hl fℂ
  refine Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae)
    (isOpen_setOf_isHarishChandraRegular I) ?_ ?_ hg
  · exact hc.comp (continuous_const.mul continuous_id).continuousOn
      (fun x hx => (isHarishChandraRegular_center_mul I z x).2 hx)
  · exact continuousOn_const.mul hc

/-- With a conull regular locus, extension by zero gives a globally central-covariant
representative of the same trace character. -/
theorem isRegularCharacterFunction_indicator {Θ : G → ℂ}
    (hΘ : LocallyIntegrable Θ μ) (hc : ContinuousOn Θ {g | IsHarishChandraRegular I g})
    (htrace : ∀ f : ManifoldTestFunction I G,
      IsTraceClass (π.integratedAction I μ f) ∧
      operatorTrace (π.integratedAction I μ f) = ∫ x, (f : G → ℂ) x * Θ x ∂μ)
    (hnull : μ {g | ¬ IsHarishChandraRegular I g} = 0) :
    π.IsRegularCharacterFunction I μ ({g | IsHarishChandraRegular I g}.indicator Θ) := by
  classical
  let R : Set G := {g | IsHarishChandraRegular I g}
  have hae : R.indicator Θ =ᵐ[μ] Θ := by
    filter_upwards [ae_iff.mpr hnull] with g hg
    exact indicator_of_mem hg Θ
  refine ⟨hc.congr (fun _ hg => indicator_of_mem hg Θ), ?_, ?_⟩
  · intro z c hz g
    have hzg := isHarishChandraRegular_center_mul I z g
    by_cases hg : g ∈ R
    · rw [indicator_of_mem (hzg.mpr hg : (z : G) * g ∈ R), indicator_of_mem hg]
      exact regularTraceRepresentative_center_mul I π μ hΘ hc htrace z c hz g hg
    · rw [indicator_of_notMem (fun hz' : (z : G) * g ∈ R => hg (hzg.mp hz')),
        indicator_of_notMem hg, mul_zero]
  · intro f
    have heq : (fun x => (f : G → ℂ) x * Θ x) =ᵐ[μ]
        fun x => (f : G → ℂ) x * R.indicator Θ x := by
      filter_upwards [hae] with x hx
      rw [hx]
    have hi : Integrable (fun x => (f : G → ℂ) x * Θ x) μ :=
      hΘ.integrable_smul_left_of_hasCompactSupport f.contMDiff.continuous f.hasCompactSupport
    exact ⟨hi.congr heq, (htrace f).1, (htrace f).2.trans (integral_congr_ae heq)⟩

end IrreducibleUnitaryHilbertRepresentation
end Langlands.Archimedean
