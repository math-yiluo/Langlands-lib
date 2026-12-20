import Langlands.Covering.KazhdanPatterson.KPJointLineRows
import Langlands.Covering.KazhdanPatterson.KPJointSpectralAsymptotic
import Langlands.Covering.KazhdanPatterson.KPRankTwoWordAsymptotic

/-! # From a single truncated pairing to the spectral correction for all words -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal Real
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global
variable {I : Type} {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The mixed product integrated on the cutoff together with the exterior
contribution of the truncated rows. -/
def lineRowTruncation (μ : Measure X) (D : Set X) (p q : X × I × ℝ → ℂ) (i : I) (t : ℝ) : ℂ :=
  (∫ x in D, p (x,i,t) ∂μ) + ∫ x in Dᶜ, q (x,i,t) ∂μ

section
variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    [SFinite μ] {p q : X × I × ℝ → ℂ}
local notation "σ" => (Measure.count.prod volume : Measure (I × ℝ))

theorem seriesIntegrable_count_lines {f : I × ℝ → ℂ} (hf : Integrable f σ) :
    SeriesIntegrable volume (fun i t => f (i,t)) := by
  refine ⟨?_, Measure.ae_count_iff.mp hf.prod_right_ae⟩
  have h := hf.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hf.1.enorm, lintegral_count] at h
  exact h

theorem lineRowTruncation_integrable {D : Set X} (hp : Integrable p ((μ.restrict D).prod σ))
    (hq : Integrable q (μ.prod σ)) : SeriesIntegrable volume (lineRowTruncation μ D p q) := by
  have hi : Integrable q ((μ.restrict Dᶜ).prod σ) :=
    hq.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact seriesIntegrable_count_lines (hp.integral_prod_right.add hi.integral_prod_right)

/-- Omitted volume tending to zero controls the exterior term simultaneously
for every fixed word, without requiring the cutoffs to be nested. -/
theorem lineRowTruncation_tendsto {W : Type} {v : I → ℝ → W → Pair}
    (hv : ∀ i w, UnitaryLine fun t => v i t w) {D : ℝ → Set X}
    (ho : Tendsto (fun R => μ (D R)ᶜ) atTop (𝓝 0))
    (hp : ∀ R, Integrable p ((μ.restrict (D R)).prod σ)) (hq : Integrable q (μ.prod σ))
    (l : List (W × ℕ × ℤ)) :
    Tendsto (fun R => lineSum (fun i t => word l (v i t) * lineRowTruncation μ (D R) p q i t) -
      lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ)) atTop (𝓝 0) := by
  have h := integrable_word_product hv l hq
  refine (h.integral_prod_left.tendsto_setIntegral_nhds_zero (s := fun R => (D R)ᶜ) ho).congr' ?_
  refine Eventually.of_forall fun R => ?_
  have hq' : Integrable q ((μ.restrict (D R)ᶜ).prod σ) :=
    hq.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have h₁ := (seriesIntegrable_count_lines (hp R).integral_prod_right).word_mul hv l
  have h₂ := (lineRowTruncation_integrable (hp R) hq).word_mul hv l
  dsimp only
  rw [← integral_prod _ (integrable_word_product hv l hq'), integral_word_product hv l hq',
    ← lineSum_sub h₂ h₁]
  apply lineSum_congr
  refine ae_of_all _ fun t i => ?_
  simp only [lineRowTruncation, mul_add, add_sub_cancel_left]
end

variable {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}
    {v : I → ℝ → {w // w ∉ V} → Pair} {a b c d : I → ℝ → ℂ}
local notation "W" => {w // w ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

/-- Only indices with nonzero crossed coefficient at zero need a global pair
of characters. -/
theorem weylAtom_correction (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (hc : IsPoleNumerator c) (hz : ∀ i, c i 0 ≠ 0 → IsHeckePair V (v i 0)) :
    SpectralCorrection V (weylAtom v c 1) := by
  let S := {i | c i 0 ≠ 0}
  have hs := SpectralCorrection.fixed (z := fun i : S => v i.val 0)
    (fun i w => (hv i.val w).bounds 0) (fun i => hz i.val i.property)
    (hc.2.2.1.subtype S)
  convert hs.scale (π : ℂ) using 1
  funext l
  rw [weylAtom, div_one]
  congr 1
  symm
  refine tsum_subtype_eq_of_support_subset (f := fun i => word l (v i 0) * c i 0) (s := S) ?_
  intro i hi
  exact fun h => hi (by dsimp only; rw [h,mul_zero])

variable [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] [SFinite μ]
    {p q : X × I × ℝ → ℂ} {D : ℝ → Set X}
local notation "σ" => (Measure.count.prod volume : Measure (I × ℝ))

/-- A Maass–Selberg diagonal for the unweighted pairing gives the entire
spectral asymptotic, allowing null sets in the real parameter. -/
theorem spectralAsymptotic_of_lineTruncation
    (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (ho : Tendsto (fun R => μ (D R)ᶜ) atTop (𝓝 0))
    (hp : ∀ R, Integrable p ((μ.restrict (D R)).prod σ)) (hq : Integrable q (μ.prod σ))
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d) (he : ∀ i, c i 0 = d i 0)
    (hz : ∀ i, c i 0 ≠ 0 → IsHeckePair V (v i 0))
    (hm : ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂volume, ∀ i,
      lineRowTruncation μ (D R) p q i t = 2 * R * a i t + b i t +
        π * pairedPole (c i) (d i) (R / π) t) :
    SpectralAsymptotic V 0 (fun R l =>
      lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ)) := by
  let P := fun (R : ℝ) i t => 2 * R * a i t + b i t + π * pairedPole (c i) (d i) (R / π) t
  have hP : DiagonalExpansion P a b c d := by
    refine ⟨he,?_⟩
    filter_upwards [hm] with R hR
    exact ⟨(lineRowTruncation_integrable (hp R) hq).congr hR, fun _ _ _ => rfl⟩
  let F := fun R (l : Words) => lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ)
  have h := hP.lineAsymptotic (F := F) (m := 1) hc hd hv (fun l => by
    refine (lineRowTruncation_tendsto hv ho hp hq l).congr' ?_
    filter_upwards [hm] with R hR
    rw [div_one]
    exact congrArg (· - F R l) (lineSum_congr (hR.mono fun t ht i =>
      congrArg (word l (v i t) * ·) (ht i))))
  obtain ⟨t,ht,hl⟩ := h
  refine ⟨_,ht.correction.add (weylAtom_correction hv hc hz),fun l => ?_⟩
  obtain ⟨s,hs⟩ := hl l
  rw [Pi.zero_apply,zero_add]
  refine ⟨s,(hs.add_const (weylAtom v c 1 l)).congr' (Eventually.of_forall fun R => ?_)⟩
  dsimp only [id,F]
  ring

end Langlands.KazhdanPatterson.RankTwoMoments
