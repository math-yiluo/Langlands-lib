import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Covering.KazhdanPatterson.KPEisensteinJetCuspidalComponentReduction

/-! # Line jets of holomorphic compact averages -/

noncomputable section

open MeasureTheory Filter Set Metric
open Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open scoped Topology

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

variable {r : ℕ} {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (m : Measure B) [IsProbabilityMeasure m]

/-- For a pointwise holomorphic family with continuous spatial jets and locally
uniform bounds on each compact right orbit, averaging commutes with line jets. -/
def CompactAverageLineJetStatement {r : ℕ} {E : Type*} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (m : Measure B) [IsProbabilityMeasure m] : Prop :=
  ∀ (a : C(B, ℂ)) {W : Set (Fin r → ℂ)} {G : (Fin r → ℂ) → E → ℂ}, IsOpen W →
    (∀ g, DifferentiableOn ℂ (fun ν => G ν g) W) →
    (∀ ν ∈ W, ∀ e j, Continuous (lineJet G ν e j)) →
    (∀ g, ∀ x ∈ W, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, ∀ b : B, ‖G z (g * b)‖ ≤ M) →
    (∀ g, DifferentiableOn ℂ (fun ν => coverRightCompactKernelAverage B m a (G ν) g) W) ∧
    ∀ x ∈ W, ∀ e j, lineJet (fun ν => coverRightCompactKernelAverage B m a (G ν)) x e j =
      coverRightCompactKernelAverage B m a (lineJet G x e j)

set_option maxHeartbeats 600000 in
theorem compactAverageLineJet : CompactAverageLineJetStatement (r := r) B m := by
  intro a W G hW hG hjet hbound
  let H (g : E) (z : Fin r → ℂ) (b : B) := a b * G z (g * b)
  let J (g : E) (z : Fin r → ℂ) := ∫ b, H g z b ∂m
  have hw (g : E) {φ : E → ℂ} (hφ : Continuous φ) :
      Continuous (fun b : B => a b * φ (g * b)) :=
    a.continuous.mul (hφ.comp (continuous_const.mul continuous_subtype_val))
  have hc (g : E) (z) (hz : z ∈ W) : Continuous (H g z) := by
    apply hw
    have he : lineJet G z 0 0 = G z := by funext g; simp [lineJet]
    rw [← he]
    exact hjet z hz 0 0
  have hd (g : E) (b : B) : DifferentiableOn ℂ (fun z => H g z b) W :=
    (hG _).const_mul _
  have hM (g : E) (x) (hx : x ∈ W) : ∃ M : ℝ, ∀ᶠ z in 𝓝 x, ∀ b, ‖H g z b‖ ≤ M := by
    obtain ⟨M, hM⟩ := hbound g x hx
    refine ⟨‖a‖ * M, ?_⟩
    filter_upwards [hM] with z hz b
    exact (norm_mul _ _).le.trans (mul_le_mul (a.norm_coe_le_norm b) (hz b)
      (norm_nonneg _) (norm_nonneg _))
  have hJ (g : E) : DifferentiableOn ℂ (J g) W := by
    intro x hx
    obtain ⟨M, hM⟩ := hM g x hx
    obtain ⟨V, hV, hVo, hxV⟩ := _root_.mem_nhds_iff.mp (inter_mem (hW.mem_nhds hx) hM)
    have hVW : V ⊆ W := hV.trans inter_subset_left
    have h := differentiableOn_integral_of_bounded m (H g) hVo
      (fun b => (hd g b).mono hVW) (fun z hz => (hc g z (hVW hz)).aestronglyMeasurable)
      (fun _ hK _ => ⟨M, fun z hz => (hV (hK hz)).2⟩)
    exact (h.differentiableAt (hVo.mem_nhds hxV)).differentiableWithinAt
  refine ⟨hJ, ?_⟩
  intro x hx e j
  funext g
  let L (t : ℂ) := x + t • e
  have hL : Continuous L := by unfold L; fun_prop
  have h0 : L 0 = x := by simp [L]
  obtain ⟨M, hM⟩ := hM g x hx
  have hJb : ∀ᶠ z in 𝓝 x, ‖J g z‖ < ‖J g x‖ + 1 :=
    ((hJ g).continuousOn.continuousAt (hW.mem_nhds hx)).norm.eventually
      (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ, hρ, hρL⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hL.tendsto 0).eventually (show ∀ᶠ z in 𝓝 (L 0), z ∈ W ∧
        (∀ b, ‖H g z b‖ ≤ M) ∧ ‖J g z‖ < ‖J g x‖ + 1 from
      h0.symm ▸ ((hW.eventually_mem hx).and (hM.and hJb))))
  have hLW : MapsTo L (closedBall 0 ρ) W := fun _ ht => (hρL ht).1
  let D (t : ℂ) (b : B) := H g (L t) b - J g (L t)
  have hz := integral_iteratedDeriv_mul_eq_zero (θ := fun _ : B => (1 : ℂ))
    stronglyMeasurable_const (integrable_const (μ := m) (M + (‖J g x‖ + 1))) hρ (h := D)
    (fun b => ((hd g b).sub (hJ g)).comp (by unfold L; fun_prop) hLW)
    (fun t ht => ((hc g _ (hLW (sphere_subset_closedBall ht))).sub continuous_const).stronglyMeasurable)
    (fun t ht b => by
      rw [mul_one]
      have hb := (hρL (sphere_subset_closedBall ht)).2
      exact (norm_sub_le _ _).trans (add_le_add (hb.1 b) hb.2.le))
    (fun t ht => by
      simp only [D, mul_one]
      rw [integral_sub ((hc g _ (hLW (sphere_subset_closedBall ht))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
      simp [J]) j
  have hdiff (b : B) : iteratedDeriv j (fun t => D t b) 0 * 1 =
      a b * lineJet G x e j (g * b) - iteratedDeriv j (fun t => J g (L t)) 0 := by
    have hmem : x + (0 : ℂ) • e ∈ W := by simpa using hx
    rw [mul_one]
    unfold D L
    rw [iteratedDeriv_fun_sub (LineJet.analyticAt_slice hW (hd g b) hmem).contDiffAt
      (LineJet.analyticAt_slice hW (hJ g) hmem).contDiffAt]
    unfold H lineJet
    rw [iteratedDeriv_const_mul_field]
  simp only [hdiff] at hz
  rw [integral_sub ((hw g (hjet x hx e j)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_const _), sub_eq_zero] at hz
  simp only [integral_const, probReal_univ, one_smul] at hz
  exact hz.symm

end Langlands.Covering.CentralCover
