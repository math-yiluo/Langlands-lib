import Langlands.Covering.KazhdanPatterson.KPTraceSpinAverage
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Positive convolution powers in real triangular coordinates -/

noncomputable section
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Archimedean Langlands.Hecke Langlands.Analysis
open MeasureTheory MeasureTheory.Measure
open scoped NNReal CompactlySupported

variable {m : ℕ}
local notation "A" => (Fin m → ℝ)
local notation "N" => (upperUnipotent m ℝ)
local notation "Spin" => (RealCliffordSpin m)
local notation "GL" => Langlands.GeneralLinear m ℝ

/-- A sequence starting with one factor, with a fixed scalar at each convolution. -/
def IsRealAbelSequence (c : ℝ) (B : ℕ → A → ℂ) : Prop :=
  ∀ n t, B (n+1) t = (c : ℂ) * ∫ s, B 0 s * B n (t-s)

theorem IsRealAbelSequence.double {c d : ℝ} {B C : ℕ → A → ℂ}
    (hb : IsRealAbelSequence c B) (hc : IsRealAbelSequence d C) (hd : 0 < d)
    {a : ℂ} (h : ∀ t, B 0 t = a * C 0 ((2 : ℝ) • t)) (n : ℕ) (t : A) :
    B n t = a ^ (n+1) * ((c / (d * 2^m) : ℝ) : ℂ) ^ n * C n ((2 : ℝ) • t) := by
  induction n generalizing t with
  | zero => simpa using h t
  | succ n ih =>
    rw [hb, hc]
    let b := fun s : A => C 0 s * C n ((2 : ℝ) • t - s)
    have he (s : A) : B 0 s * B n (t-s) =
        (a * (a ^ (n+1) * ((c / (d * 2^m) : ℝ) : ℂ) ^ n)) * b ((2 : ℝ) • s) := by
      rw [h, ih, smul_sub]
      unfold b
      ring
    simp_rw [he]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume b (2 : ℝ)
      (hR := by norm_num), Module.finrank_pi, Fintype.card_fin, Complex.real_smul]
    unfold b
    rw [pow_succ a (n+1), pow_succ ((c / (d * 2^m) : ℝ) : ℂ) n]
    push_cast
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
    field_simp

namespace RealTriangularLift

/-- Jacobian from unipotent entries to the upper entries after the diagonal. -/
def rowWeight (t : A) : ℝ := ∏ p : UpperEntryPair m, Real.exp (t p.1.1)

theorem rowWeight_add (s t : A) : rowWeight (s+t) = rowWeight s * rowWeight t := by
  simp only [rowWeight, Pi.add_apply, Real.exp_add, Finset.prod_mul_distrib]

variable {G : Type*} [Group G] [TopologicalSpace G] (D : RealTriangularLift m G)
  [MeasurableSpace (upperUnipotent m ℝ)] (ν : Measure (upperUnipotent m ℝ))

/-- Abel transform with raw upper-entry Lebesgue normalization for entry Haar measure. -/
def abel (F : G → ℂ) (t : A) : ℂ := (rowWeight t : ℂ) * D.average ν F t

theorem isRealAbelSequence_of_average {c : ℝ} {F : ℕ → G → ℂ}
    (h : IsRealAbelSequence c (fun n => D.average ν (F n))) :
    IsRealAbelSequence c (fun n => D.abel ν (F n)) := by
  intro n t
  dsimp only [abel]
  have hn := h n t
  dsimp only at hn
  rw [hn, mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have he : rowWeight t = rowWeight s * rowWeight (t-s) := by rw [← rowWeight_add, add_sub_cancel]
  rw [he, Complex.ofReal_mul]
  ring

section SpinPowers
variable [BorelSpace (upperUnipotent m ℝ)] [ν.IsHaarMeasure] [SigmaFinite ν]
  [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- The same positive convolution factor works for all spin radial functions supported
in the open subgroup parametrized by the lift and spin group. -/
theorem exists_spin_abel_factor (j : Spin →* G) (hj : Continuous j) (hr : D.HasSpinReflections j)
    (H : Subgroup G) (ho : IsOpen (H : Set G)) (hl : ∀ x, D.lift x ∈ H) (hk : ∀ k, j k ∈ H)
    (h : ∀ g ∈ H, ∃ x k, g = D.lift x * j k) :
    ∃ d : ℝ, 0 < d ∧ ∀ F : C_c(G, ℂ), D.IsSpinRadial j F → (∀ g ∉ H, F g = 0) →
      IsRealAbelSequence d (fun n => D.abel ν (compactlySupportedMulConvolutionPowers μ F n)) := by
  let : MeasurableSpace Spin := borel _
  have : BorelSpace Spin := ⟨rfl⟩
  let κ : Measure Spin := haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : κ.IsHaarMeasure := by unfold κ; infer_instance
  have : IsProbabilityMeasure κ := ⟨haarMeasure_self⟩
  have : κ.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace κ
  obtain ⟨c,hc,hμ⟩ := D.exists_haar_chart_restrict ν μ κ j hj H ho hl hk h
  have hi : (∫ s, realSpinTrace m s * realSpinTrace m s⁻¹ ∂κ) = (realSpinDegree m : ℝ)⁻¹ := by
    have hD : (realSpinDegree m : ℝ) ≠ 0 := by exact_mod_cast (realSpinDegree_pos m).ne'
    apply mul_left_cancel₀ hD
    simpa only [realSpinTrace_inv, ← sq, mul_inv_cancel₀ hD] using integral_realSpinTrace_sq κ
  refine ⟨(c : ℝ) * (realSpinDegree m : ℝ)⁻¹, mul_pos hc (inv_pos.mpr ?_), ?_⟩
  · exact_mod_cast realSpinDegree_pos m
  intro F hf hF
  apply D.isRealAbelSequence_of_average
  intro n t
  have he := D.average_convolution_scalar ν hj κ μ hμ F
    (compactlySupportedMulConvolutionPowers μ F n) hF (realSpinTrace m)
    (hf.average_right ν hr) ((hf.powers μ n).average_left ν hr) t
  rw [hi] at he
  rw [Complex.ofReal_mul]
  exact he

end SpinPowers
section LinearPowers
open scoped Matrix.Norms.Operator
variable [MeasurableSpace (Langlands.GeneralLinear m ℝ)] [BorelSpace (Langlands.GeneralLinear m ℝ)]
  [BorelSpace (upperUnipotent m ℝ)] [ν.IsHaarMeasure] [SigmaFinite ν]
  (μ : Measure (Langlands.GeneralLinear m ℝ)) [μ.IsHaarMeasure]

private instance : SecondCountableTopology GL :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
private instance : LocallyCompactSpace GL :=
  Units.isOpenEmbedding_val.locallyCompactSpace

local notation "K" => (unitaryCompact ℝ m)

/-- The linear specialization with orthogonally bi-invariant functions. -/
theorem exists_linear_abel_factor (E : RealTriangularLift m GL) (he : E.proj = MonoidHom.id _) :
    ∃ c : ℝ, 0 < c ∧ ∀ F : C_c(GL, ℂ),
      (∀ k : K, ∀ g, F (g * k.val) = F g) → (∀ k : K, ∀ g, F (k.val * g) = F g) →
      IsRealAbelSequence c (fun n => E.abel ν (compactlySupportedMulConvolutionPowers μ F n)) := by
  have : CompactSpace K := RealPrincipalSeriesDuality.compactSpace_unitaryCompact m
  let κ : Measure K := haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  have : κ.IsHaarMeasure := by unfold κ; infer_instance
  have : IsProbabilityMeasure κ := ⟨haarMeasure_self⟩
  have hj : Continuous (K).subtype := continuous_subtype_val
  have hd (g : GL) : ∃ x k, g = E.lift x * (K).subtype k := by
    have hg := E.lift_kpart g
    rw [he] at hg
    exact ⟨_, _, hg.symm⟩
  obtain ⟨c,hc,hμ⟩ := E.exists_haar_chart ν μ κ (K).subtype hj hd
  have hμ' : μ.restrict Set.univ = c • (((volume.prod ν).prod κ).map (E.chart (K).subtype)) :=
    (Measure.restrict_univ).trans hμ
  refine ⟨c, hc, ?_⟩
  intro F hfr hfl
  apply E.isRealAbelSequence_of_average
  intro n t
  let J := compactlySupportedMulConvolutionPowers μ F n
  have hjl (k : K) (g : GL) : J (k.val * g) = J g := by
    unfold J
    cases n with
    | zero => exact hfl k g
    | succ n =>
      let W := compactlySupportedMulConvolutionPowers μ F n
      change convolutionIntegral μ F W (k.val * g) = convolutionIntegral μ F W g
      rw [convolutionIntegral, convolutionIntegral, ← integral_mul_left_eq_self
        (fun y => F y * W (y⁻¹ * (k.val * g))) k.val]
      simp only [hfl k, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  have hf (k : K) (s : A) : E.average ν (fun g => F (g * (K).subtype k)) s =
      (1 : ℝ) • E.average ν F s := by simp only [Subgroup.coe_subtype, hfr, one_smul]
  have hh (k : K) (s : A) : E.average ν (fun g => J ((K).subtype k * g)) s =
      (1 : ℝ) • E.average ν J s := by simp only [Subgroup.coe_subtype, hjl, one_smul]
  have h := E.average_convolution_scalar ν hj κ μ hμ' F J
    (fun _ h => (h (Set.mem_univ _)).elim) (fun _ => 1) hf hh t
  simp only [integral_const, probReal_univ, one_smul, Complex.ofReal_one, mul_one] at h
  exact h

end LinearPowers
end RealTriangularLift
end Langlands.KazhdanPatterson
