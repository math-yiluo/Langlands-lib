import Langlands.Representation.RealReductive.SphericalFunctionProduct
import Langlands.Representation.RealReductive.TemperedXiIntegrability
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Integrability from spherical decay and Haar growth on shells -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

open RealReductiveGroup

universe u v

private theorem memLp_of_exponential_bounds {X : Type v} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : AEStronglyMeasurable f μ)
    {p a b C D : ℝ} (hp : 0 < p) (hgap : a < b * p)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (S : ℕ → Set X) (hS : ∀ n, MeasurableSet (S n)) (hcover : ⋃ n, S n = univ)
    (hvol : ∀ n : ℕ, μ (S n) ≤ ENNReal.ofReal (C * Real.exp (a * n)))
    (hdec : ∀ n : ℕ, ∀ x ∈ S n, ‖f x‖ ≤ D * Real.exp (-b * n)) :
    MemLp f (ENNReal.ofReal p) μ := by
  change eLpNorm f (ENNReal.ofReal p) μ < ∞
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le]
  apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
  let bound : ℕ → ℝ := fun n => (D ^ p * C) * Real.exp ((a - b * p) * n)
  have hbound_nonneg (n : ℕ) : 0 ≤ bound n := by
    dsimp [bound]
    positivity
  have hbound_sum : Summable bound := by
    have hsum : Summable (fun n : ℕ => Real.exp ((n : ℝ) * (a - b * p))) :=
      Real.summable_exp_nat_mul_iff.mpr (sub_neg.mpr hgap)
    simpa only [bound, mul_comm (a - b * p)] using hsum.mul_left (D ^ p * C)
  have hshell (n : ℕ) :
      (∫⁻ x in S n, ‖f x‖ₑ ^ p ∂μ) ≤ ENNReal.ofReal (bound n) := by
    calc
      _ ≤ ∫⁻ _ in S n, ENNReal.ofReal (D * Real.exp (-b * n)) ^ p ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (hS n)] with x hx
        rw [← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hdec n x hx)) hp.le
      _ ≤ ENNReal.ofReal (D * Real.exp (-b * n)) ^ p *
          ENNReal.ofReal (C * Real.exp (a * n)) := by
        rw [setLIntegral_const]
        exact mul_le_mul_of_nonneg_left (hvol n) zero_le
      _ = ENNReal.ofReal (bound n) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.mul_rpow hD (Real.exp_nonneg _), ← Real.exp_mul]
        unfold bound
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
  apply ne_of_lt
  calc
    (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) = ∫⁻ x in ⋃ n, S n, ‖f x‖ₑ ^ p ∂μ := by rw [hcover, Measure.restrict_univ]
    _ ≤ ∑' n, ∫⁻ x in S n, ‖f x‖ₑ ^ p ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal (bound n) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (∑' n, bound n) := (ENNReal.ofReal_tsum_of_nonneg hbound_nonneg hbound_sum).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-- On a countable measurable cover of `⁰G`, the Haar mass has exponential rate at most
two and the spherical function decays at exponential rate at least one, up to arbitrary
positive losses in the exponents. -/
def SphericalXiShellBoundsStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G),
    R.IsInnerType →
      ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] (μ : Measure R.zeroGroup),
        μ.IsHaarMeasure → ∀ d : R.IwasawaCoordinates,
          ∃ S : ℕ → Set R.zeroGroup, (∀ n, MeasurableSet (S n)) ∧ (⋃ n, S n = univ) ∧
            (∀ a : ℝ, 2 < a → ∃ C : ℝ, 0 ≤ C ∧
              ∀ n : ℕ, μ (S n) ≤ ENNReal.ofReal (C * Real.exp (a * n))) ∧
            (∀ b : ℝ, 0 < b → b < 1 → ∃ D : ℝ, 0 ≤ D ∧
              ∀ n : ℕ, ∀ g ∈ S n, sphericalXi d (g : G) ≤ D * Real.exp (-b * n))

theorem sphericalXiLp_of_shellBounds (h : SphericalXiShellBoundsStatement.{u, v}) :
    SphericalXiLpStatement.{u, v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR _ _ μ hμ d p hp
  obtain ⟨S, hS, hcover, hvol, hdec⟩ := h 𝔸 G R hR μ hμ d
  let q := (p + 2) / 2
  let a := (q + 2) / 2
  let b := q / p
  have hq : 2 < q := by dsimp [q]; linarith
  have hp0 : 0 < p := by linarith
  have hb : 0 < b := div_pos (by linarith) hp0
  have hbp : b * p = q := div_mul_cancel₀ _ hp0.ne'
  have ha : 2 < a := by dsimp [a]; linarith
  have hgap : a < b * p := by rw [hbp]; dsimp [a]; linarith
  have hb1 : b < 1 := (div_lt_one hp0).mpr (by dsimp [q]; linarith)
  obtain ⟨C, hC, hCbound⟩ := hvol a ha
  obtain ⟨D, hD, hDbound⟩ := hdec b hb hb1
  have hc : Continuous (fun g : R.zeroGroup => sphericalXi d (g : G)) :=
    (continuous_sphericalXi d).comp continuous_subtype_val
  apply memLp_of_exponential_bounds hc.aestronglyMeasurable hp0 hgap hC hD S hS hcover hCbound
  intro n g hg
  rw [Real.norm_of_nonneg (sphericalXi_pos d (g : G)).le]
  exact hDbound n g hg

end Langlands.RealReductive
