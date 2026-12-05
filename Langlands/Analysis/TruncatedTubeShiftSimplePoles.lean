import Langlands.Analysis.LineBallSliceIntegral
import Langlands.Analysis.VerticalSegmentShiftSimplePoles

/-! # Moving an integral over a truncated tube across simple poles -/

noncomputable section

open Complex MeasureTheory Set
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

variable {X : Type*} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- The truncated tube `{(x, t) | ‖v x + t • e‖ ≤ R}` over a parameter space `X`: the pairs
whose imaginary part `v x + t • e` lies in the closed ball of radius `R`. -/
def truncatedTube (v : X → E) (e : E) (R : ℝ) : Set (X × ℝ) :=
  {p | ‖v p.1 + p.2 • e‖ ≤ R}

theorem mem_truncatedTube {v : X → E} {e : E} {R : ℝ} {p : X × ℝ} :
    p ∈ truncatedTube v e R ↔ ‖v p.1 + p.2 • e‖ ≤ R :=
  Iff.rfl

theorem measurableSet_truncatedTube [MeasurableSpace X] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {v : X → E} (hv : Measurable v) (e : E) (R : ℝ) :
    MeasurableSet (truncatedTube v e R) :=
  measurableSet_le (((hv.comp measurable_fst).add (measurable_snd.smul_const e)).norm)
    measurable_const

/-- The integral over the truncated tube of `f x (c + t i)` is the parameter integral of the
vertical segment integrals of `f x` between the ends `lineBallLow (v x) e R` and
`lineBallHigh (v x) e R`; these segment integrals are integrable in `x`. -/
theorem setIntegral_truncatedTube_eq_integral_verticalSegmentIntegral [MeasurableSpace X]
    (μ : Measure X)
    [SFinite μ] (f : X → ℂ → ℂ) (v : X → E) {e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R)
    (hD : MeasurableSet (truncatedTube v e R)) (c : ℝ)
    (hf : IntegrableOn (fun p : X × ℝ => f p.1 (c + p.2 * I)) (truncatedTube v e R)
      (μ.prod volume)) :
    Integrable (fun x => verticalSegmentIntegral (f x) c (lineBallLow (v x) e R)
      (lineBallHigh (v x) e R)) μ ∧
      ∫ p in truncatedTube v e R, f p.1 (c + p.2 * I) ∂(μ.prod volume) =
        ∫ x, verticalSegmentIntegral (f x) c (lineBallLow (v x) e R) (lineBallHigh (v x) e R)
          ∂μ :=
  setIntegral_lineBall_eq_integral_intervalIntegral μ (fun p : X × ℝ => f p.1 (c + p.2 * I)) v
    he hR hD hf

/-- **Moving an integral over a truncated tube across indexed simple poles.** For almost every
parameter `x`, let `f x = g x / ∏_{h ∈ P} (s - q h x)`, with `g x` complex differentiable on
the rectangle with real parts in `[b, a]` and imaginary parts between
`lo x = lineBallLow (v x) e R` and `hi x = lineBallHigh (v x) e R`, with the poles `q h x`
distinct, of real part strictly between `b` and `a`, and of imaginary part different from
`lo x` and `hi x`. If the integrands on the two vertical sides are integrable on the truncated
tube and the two horizontal edge integrals are integrable in `x`, then `i` times the difference
of the tube integrals at real parts `a` and `b` is `2πi` times the parameter integral of the
residues of the poles inside the rectangles, plus the difference of the parameter integrals
of the two horizontal edges. -/
theorem setIntegral_truncatedTube_sub_eq_indexedResidues [MeasurableSpace X] {ι : Type*}
    [DecidableEq ι]
    (μ : Measure X) [SFinite μ] (P : Finset ι) (q : ι → X → ℂ) (g : X → ℂ → ℂ) (v : X → E)
    {e : E} (he : e ≠ 0) {R : ℝ} (hR : 0 ≤ R) (hD : MeasurableSet (truncatedTube v e R))
    {b a : ℝ} (hba : b ≤ a) (hq : ∀ᵐ x ∂μ, Set.InjOn (fun h => q h x) P)
    (hP : ∀ᵐ x ∂μ, ∀ h ∈ P, b < (q h x).re ∧ (q h x).re < a)
    (hPim : ∀ᵐ x ∂μ, ∀ h ∈ P,
      (q h x).im ≠ lineBallLow (v x) e R ∧ (q h x).im ≠ lineBallHigh (v x) e R)
    (hg : ∀ᵐ x ∂μ, DifferentiableOn ℂ (g x)
      (Icc b a ×ℂ Icc (lineBallLow (v x) e R) (lineBallHigh (v x) e R)))
    (ha : IntegrableOn (fun p : X × ℝ => g p.1 (a + p.2 * I) /
      ∏ h ∈ P, ((a + p.2 * I : ℂ) - q h p.1)) (truncatedTube v e R) (μ.prod volume))
    (hb : IntegrableOn (fun p : X × ℝ => g p.1 (b + p.2 * I) /
      ∏ h ∈ P, ((b + p.2 * I : ℂ) - q h p.1)) (truncatedTube v e R) (μ.prod volume))
    (htop : Integrable (fun x => horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x))
      b a (lineBallHigh (v x) e R)) μ)
    (hbot : Integrable (fun x => horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x))
      b a (lineBallLow (v x) e R)) μ) :
    I * (∫ p in truncatedTube v e R, g p.1 (a + p.2 * I) /
          ∏ h ∈ P, ((a + p.2 * I : ℂ) - q h p.1) ∂(μ.prod volume)) -
        I * (∫ p in truncatedTube v e R, g p.1 (b + p.2 * I) /
          ∏ h ∈ P, ((b + p.2 * I : ℂ) - q h p.1) ∂(μ.prod volume)) =
      (2 * Real.pi : ℂ) * I *
          (∫ x, ∑ h ∈ P with lineBallLow (v x) e R < (q h x).im ∧
              (q h x).im < lineBallHigh (v x) e R,
            indexedPoleCoefficient (g x) P (fun k => q k x) h ∂μ) +
        ((∫ x, horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a
            (lineBallHigh (v x) e R) ∂μ) -
          ∫ x, horizontalSegmentIntegral (fun s => g x s / ∏ h ∈ P, (s - q h x)) b a
            (lineBallLow (v x) e R) ∂μ) := by
  obtain ⟨hia, hEa⟩ := setIntegral_truncatedTube_eq_integral_verticalSegmentIntegral μ
    (fun x s => g x s / ∏ h ∈ P, (s - q h x)) v he hR hD a ha
  obtain ⟨hib, hEb⟩ := setIntegral_truncatedTube_eq_integral_verticalSegmentIntegral μ
    (fun x s => g x s / ∏ h ∈ P, (s - q h x)) v he hR hD b hb
  rw [hEa, hEb]
  exact integral_verticalSegmentIntegral_sub_eq_indexedResidues μ P q g
    (fun x => lineBallLow (v x) e R) (fun x => lineBallHigh (v x) e R) hba
    (Filter.Eventually.of_forall fun x => lineBallLow_le_lineBallHigh (v x) e R) hq hP hPim hg
    hia hib htop hbot

end Langlands.Analysis
