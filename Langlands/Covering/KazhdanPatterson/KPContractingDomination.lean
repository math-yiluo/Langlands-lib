import Langlands.Covering.KazhdanPatterson.KPContractingIntegral

/-! # Dominated convergence for contracting double-coset tests -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Set Filter
open HarmonicAnalysis Hecke.TestFunction BaseChange Jacquet ContractingAverage
open HarmonicAnalysis.Distribution.RenardHecke
open scoped _root_.Topology

/-- Decay of the normalized averages follows from decay on the compact Levi
piece with a common majorant obtained from one translated class function. -/
def KPContractingDominationStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {N M O : Subgroup G},
    IsClosed (N : Set G) → IsClosed (M : Set G) →
    M ≤ Subgroup.normalizer N → M ≤ Subgroup.normalizer O →
    ∀ (g : G), (∀ k : ℕ, 0 < k → IsIwahoriContraction K N M O (g^k)) →
    (∀ k : ℕ, 0 < k → ∀ m ∈ M, g^k*m = m*g^k) →
    (∀ k : ℕ, 0 < k → ∀ L : OpenSubgroup G, ∃ J : OpenSubgroup G, J ≤ L ∧
      IsIwahoriContraction J N M O (g^k)) →
    ∀ {θ d : G → ℂ}, LocallyIntegrable θ μ → Measurable θ →
    (∀ a ∈ K, ∀ x : G, θ (a*x*a⁻¹) = θ x) → LocallyIntegrable d μ → Measurable d →
    (∀ a ∈ K, ∀ x : G, d (a*x*a⁻¹) = d x) → ∀ (q : ℂ) (B : ℝ),
    (∀ m ∈ K.toSubgroup ⊓ M, ∀ k : ℕ, 0 < k → ‖q^k * θ (m*g^k)‖ ≤ B * ‖d (m*g)‖) →
    (∀ m ∈ K.toSubgroup ⊓ M, Tendsto (fun k : ℕ => q^k * θ (m*g^k)) atTop (𝓝 0)) →
    Tendsto (fun k : ℕ => q^k * ∫ x, kpContractingTest μ K hK g k x * θ x ∂μ) atTop (𝓝 0)

theorem kpContractingDomination : KPContractingDominationStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ K hK N M O hN hM hMN hMO g hg hc hb θ d hθ mθ iθ hd md id' q B hB ht
  let H := K.toSubgroup ⊓ M
  have hH : IsCompact (H : Set G) := hK.inter_right hM
  let : CompactSpace H := isCompact_iff_compactSpace.mp hH
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  let ν : Measure H := haarMeasure ⊤
  let φ := kpContractingTest μ K hK g 1
  have hav (f : G → ℂ) (hf : LocallyIntegrable f μ) (mf : Measurable f)
      (if' : ∀ a ∈ K, ∀ x : G, f (a*x*a⁻¹) = f x) :
      (∫ x, φ x * f x ∂μ) = ∫ m : H, f (m.val*g) ∂ν := by
    have e := kpContractingIntegral μ K hK hN hM hMN hMO g 1 (hg 1 one_pos) (hc 1 one_pos)
      (hb 1 one_pos) hf mf if'
    rw [pow_one] at e
    exact e
  have hdom : Integrable (fun m : H => d (m.val*g)) ν := by
    by_contra h
    have h' : ¬ Integrable (fun m : H => d (m.val*g) + 1) ν := by
      intro hi
      exact h (by simpa only [Pi.sub_def, add_sub_cancel_right] using hi.sub (integrable_const (1 : ℂ)))
    have hi : Integrable (fun x => φ x * d x) μ := by
      simpa only [smul_eq_mul] using hd.integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) φ.continuous φ.hasCompactSupport
    have hj : Integrable (fun x => φ x * (1 : ℂ)) μ := by
      simpa only [smul_eq_mul] using (locallyIntegrable_const (μ := μ) (1 : ℂ)).integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) φ.continuous φ.hasCompactSupport
    have e := hav (fun x => d x + 1) (hd.add (locallyIntegrable_const 1))
      (md.add measurable_const) (fun a ha x => by rw [id' a ha])
    simp only [mul_add] at e
    rw [integral_add hi hj, hav d hd md id',
      hav (fun _ => 1) (locallyIntegrable_const 1) measurable_const (fun _ _ _ => rfl),
      integral_undef h, integral_undef h'] at e
    simp [ν] at e
  let F (k : ℕ) (m : H) := q^k * θ (m.val*g^k)
  have hl : Tendsto (fun k => ∫ m, F k m ∂ν) atTop (𝓝 (∫ _ : H, (0 : ℂ) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun m : H => B * ‖d (m.val*g)‖)
    · filter_upwards with k
      exact (measurable_const.mul (mθ.comp
        (show Continuous (fun m : H => m.val*g^k) by fun_prop).measurable)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact Eventually.of_forall fun m => hB _ m.property k hk
    · exact hdom.norm.const_mul B
    · exact Eventually.of_forall fun m => ht _ m.property
  rw [integral_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [kpContractingIntegral μ K hK hN hM hMN hMO g k (hg k hk) (hc k hk) (hb k hk) hθ mθ iθ]
  exact integral_const_mul _ _

end Langlands.KazhdanPatterson
