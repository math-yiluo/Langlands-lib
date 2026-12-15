import Langlands.Covering.KazhdanPatterson.KPLinearSpectralMass
import Langlands.Covering.KazhdanPatterson.KPHeightPlancherel

noncomputable section

set_option autoImplicit false
open MeasureTheory Set Function
open scoped Pointwise Real

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.ArchimedeanGL

variable {F : Type*} [Field F] [NumberField F] {n : ℕ}
  [MeasurableSpace (InfiniteAdelicGL F n)] [BorelSpace (InfiniteAdelicGL F n)]
  (μ : Measure (InfiniteAdelicGL F n)) [μ.IsHaarMeasure]

local notation "G" => InfiniteAdelicGL F n
local notation "Test" => SmoothCompactKernel F n

variable {X : Type*} (k : X → InfiniteAdelicGL F n) (H : InfiniteAdelicGL F n → ℝ) (a : ℝ → InfiniteAdelicGL F n)

/-- The compact picture of the normalized height character, with Fourier parameter s. -/
def kpHeightSection (p : X × ℝ) (g : G) : ℂ :=
  (Real.exp (H (k p.1 * g) / 2) : ℂ) *
    Complex.exp ((↑(-2 * π * inner ℝ (H (k p.1 * g)) p.2) : ℂ) * Complex.I)

variable [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X]
  [MeasurableSpace X] [BorelSpace X] (ρ : Measure X) [IsProbabilityMeasure ρ]
  (hk : Continuous k) (hH : Continuous H) (ha : Continuous a) (hs : ∀ t g, H (a t * g) = t + H g)

include hk hH ha hs in
theorem kpHeightSection_plancherel (φ : Test) :
    let f := fun (x : X) (g : G) => φ.val.val ((k x)⁻¹ * g) * (Real.exp (H g / 2) : ℂ)
    Integrable (fun p => ‖kpArchTransform μ (kpHeightSection k H) φ p‖ ^ 2) (ρ.prod volume) ∧
      kpArchSpectralMass μ (kpHeightSection k H) (ρ.prod volume) φ =
        ((∫ p : X × ℝ, ‖kpHeightDensity μ H a (f p.1) p.2‖ ^ 2 ∂ρ.prod volume : ℝ) : ℂ) := by
  intro f
  have hc : Continuous (uncurry f) := by
    have hcφ := ArchimedeanGL.continuous F n φ.val
    unfold f uncurry
    fun_prop
  have ht := (isCompact_range hk).mul φ.property.isCompact
  have hf (x : X) : support (f x) ⊆ range k * tsupport φ.val.val := by
    intro g hg
    change φ.val.val ((k x)⁻¹ * g) * (Real.exp (H g / 2) : ℂ) ≠ 0 at hg
    exact ⟨k x, mem_range_self x, (k x)⁻¹ * g, subset_tsupport _ (left_ne_zero_of_mul hg),
      mul_inv_cancel_left _ _⟩
  have he : kpArchTransform μ (kpHeightSection k H) φ = kpHeightFourier μ H f := by
    funext p
    unfold kpArchTransform kpHeightFourier
    conv_rhs => rw [← integral_mul_left_eq_self _ (k p.1)]
    simp only [f, inv_mul_cancel_left, kpHeightSection, mul_assoc]
  rw [kpArchSpectralMass, he]
  have : SigmaFinite μ := sigmaFinite_of_locallyFinite
  have : SFinite μ := instSFiniteOfSigmaFinite
  obtain ⟨h₁, h₂⟩ := kpHeightFourier_plancherel μ H a ρ hH ha hs hc ht hf
  exact ⟨h₁, congrArg Complex.ofReal h₂⟩

include hk hH ha hs in
/-- The compact-picture mass can exceed any fixed multiple of the squared L¹ norm. -/
theorem kpHeightSection_unbounded (h0 : ∀ x, H (k x) = 0) (R : ℝ) (hR : 0 < R) :
    ∃ φ : Test, R * (∫ g, ‖φ.val.val g‖ ∂μ) ^ 2 <
      ‖kpArchSpectralMass μ (kpHeightSection k H) (ρ.prod volume) φ‖ := by
  refine kpArchSpectralMass_unbounded μ (kpHeightSection k H) (ρ.prod volume) ?_ ?_ ?_
    (fun φ => (kpHeightSection_plancherel μ k H a ρ hk hH ha hs φ).1) R hR
  · unfold kpHeightSection uncurry
    fun_prop
  · intro p
    simp [kpHeightSection, h0]
  · intro B hB
    refine ⟨univ ×ˢ Icc (0 : ℝ) (B + 1), isCompact_univ.prod isCompact_Icc, ?_⟩
    rw [measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def,
      Real.volume_real_Icc_of_le (by positivity)]
    linarith

end Langlands.KazhdanPatterson
