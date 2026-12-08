import Langlands.Global.GeneralLinearResidualBlockSwapConvergence
import Langlands.Analysis.Meromorphic.TwistedIntegralContinuation

/-! # Holomorphy of the ordinary block-swap integral -/

noncomputable section

open NumberField MeasureTheory
open scoped NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization)
open AdelicBlockParabolic AdelicBlockDeterminantCharacter
open PrimitiveAdelicHeight (standardCompact)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.OpenCellContinuity (continuous_openCellUnipotent)
open Langlands.Analysis.Meromorphic
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

/-- The real logarithm of the two-block height in the line parameter. -/
def blockSwapLogHeight (g : AdelicGL F (r + t + 2)) : ℝ :=
  Real.log ‖heightPower F r t 1 g‖

private theorem heightPower_eq_exp (g : AdelicGL F (r + t + 2)) (s : ℂ) :
    heightPower F r t s g = Complex.exp ((blockSwapLogHeight (r := r) (t := t) g : ℂ) * s) := by
  obtain ⟨p, k, hk, hpk⟩ := exists_parabolic_factor' F r t g
  let a := Real.log ((parabolicCharacter F (blockShape r t) p : ℝ≥0) : ℝ)
  let d : ℝ := ((r + t + 2 : ℕ) : ℝ)
  have h (z : ℂ) : heightPower F r t z g = Complex.exp ((a / d : ℝ) * z) := by
    rw [heightPower_eq z p hk hpk]
    congr 1
    dsimp [a, d]
    rw [Complex.ofReal_div, Complex.ofReal_natCast]
    ring
  rw [h, blockSwapLogHeight, h, mul_one, Complex.norm_exp, Complex.ofReal_re, Real.log_exp]

theorem continuous_blockSwapLogHeight :
    Continuous (blockSwapLogHeight (F := F) (r := r) (t := t)) :=
  (continuous_heightPower (F := F) (r := r) (t := t) 1).norm.log fun g => by
    rw [norm_ne_zero_iff, heightPower_eq_exp]
    exact Complex.exp_ne_zero _

local notation "Mat" => Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)

private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles F)) :=
  borel _

private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Adeles F)) := ⟨rfl⟩

/-- The ordinary block-swap integral is holomorphic on any open set on which its kernels
are integrable for the given measure. -/
theorem differentiableOn_integral_blockSwapTwistedKernel
    (φ : AdelicGL F (r + t + 2) → ℂ) (g : AdelicGL F (r + t + 2)) (μ : Measure Mat)
    {O : Set ℂ} (hO : IsOpen O)
    (hint : ∀ s ∈ O, Integrable (blockSwapTwistedKernel φ s g) μ) :
    DifferentiableOn ℂ (fun s => ∫ Y, blockSwapTwistedKernel φ s g Y ∂μ) O := by
  let q : Mat → AdelicGL F (r + t + 2) := fun Y =>
    openCellWeyl F r t * openCellUnipotent F r t Y * g
  let c : Mat → Fin 1 → ℂ := fun Y _ => blockSwapLogHeight (r := r) (t := t) (q Y)
  have hq : Continuous q :=
    (continuous_const.mul continuous_openCellUnipotent).mul continuous_const
  have hc : AEStronglyMeasurable c μ :=
    (continuous_pi fun _ =>
      Complex.continuous_ofReal.comp (continuous_blockSwapLogHeight.comp hq)).aestronglyMeasurable
  let W : Set (Fin 1 → ℂ) := (fun z => z 0) ⁻¹' O
  have hW : IsOpen W := hO.preimage (continuous_apply 0)
  have hk (z : Fin 1 → ℂ) (Y : Mat) :
      φ (q Y) * Complex.exp (pairingCLM 1 (c Y) z) = blockSwapTwistedKernel φ (z 0) g Y := by
    rw [pairingCLM_apply, Fin.sum_univ_one, blockSwapTwistedKernel, Oneplace.twisted, heightPower_eq_exp]
  have hint' (z : Fin 1 → ℂ) (hz : z ∈ W) :
      Integrable (fun Y => φ (q Y) * Complex.exp (pairingCLM 1 (c Y) z)) μ :=
    (hint (z 0) hz).congr (Filter.Eventually.of_forall fun Y => (hk z Y).symm)
  have hd := differentiableOn_integral_mul_cexp_pairing (φ ∘ q) c hc hW hint'
  have he : Differentiable ℂ (fun s : ℂ => fun _ : Fin 1 => s) :=
    differentiable_pi.mpr fun _ => differentiable_id
  refine (hd.comp he.differentiableOn (fun _ hs => hs)).congr (fun s _ => ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall fun Y => (hk (fun _ => s) Y).symm)

/-- For a cuspidal-pair section the ordinary block-swap integral is holomorphic on a
right half-plane, also for every restriction of the rectangle measure on the cell. -/
theorem exists_differentiableOn_integral_blockSwapTwistedKernel
    [CompactSpace (AdeleQuotient F)] {T : CuspidalOperatorRealization F r}
    {T' : CuspidalOperatorRealization F t} {φ : AdelicGL F (r + t + 2) → ℂ}
    (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, ∀ (g : standardCompact F (r + t + 2)) (μ : Measure Mat),
      μ ≤ rectangleMeasure F (t + 1) (r + 1) →
      DifferentiableOn ℂ (fun s => ∫ Y, blockSwapTwistedKernel φ s g.val Y ∂μ)
        {s | σ < s.re} := by
  obtain ⟨σ, hσ⟩ := exists_integrable_blockSwapTwistedKernel hφ
  exact ⟨σ, fun g μ hμ => differentiableOn_integral_blockSwapTwistedKernel φ g.val μ
    (isOpen_lt continuous_const Complex.continuous_re)
    (fun s hs => (hσ s hs g).mono_measure hμ)⟩

end Langlands.Global.GeneralLinearResidual
