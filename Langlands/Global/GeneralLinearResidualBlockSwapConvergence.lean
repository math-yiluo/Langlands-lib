import Langlands.Global.GeneralLinearResidualBlockSwapOneplaceIntegral
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellPointwise
import Langlands.Global.RankinSelberg.DualExpansionRectMeasure

/-! # Absolute convergence of the ordinary block-swap kernel -/

noncomputable section

open NumberField MeasureTheory
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Global.GeneralLinearResidual

open Automorphic (CuspidalOperatorRealization)
open AdelicBlockParabolic AdelicBlockDeterminantCharacter
open PrimitiveAdelicHeight (standardCompact)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open CuspidalPairEisenstein.OpenCellBound CuspidalPairEisenstein.OpenCellDeterminant
open CuspidalPairEisenstein.OpenCellMajorant CuspidalPairEisenstein.OpenCellPointwise
open RankinSelbergGlobal (rectangleMeasure)

/-- A real parameter threshold for the determinant majorant with normalized slice exponents
`β₁` and `β₂`. Both the archimedean dimension and the finite-place integrability constraint
enter the bound. -/
def blockSwapConvergenceThreshold (F : Type u) [Field F] [NumberField F]
    (r t : ℕ) (β₁ β₂ : ℝ) : ℝ :=
  max (Module.finrank ℝ (RankinSelbergGlobal.EqualAnalytic.ArchRow F ((t + 1) * (r + 1))) : ℝ)
    ((((t + 1) * (r + 1) : ℕ) : ℝ) + 1) -
    (((r + t + 2 : ℕ) : ℝ) / 2 + β₁ - β₂)

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r t : ℕ}
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {φ : AdelicGL F (r + t + 2) → ℂ}

private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles F)) :=
  borel _

private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Adeles F)) := ⟨rfl⟩

/-- The ordinary twisted kernel at any standard compact point is integrable above the
threshold determined by a bound for the normalized Levi slices. -/
theorem integrable_blockSwapTwistedKernel_of_slice_bound (hφ : IsSection T T' φ)
    {β₁ β₂ C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ (k : standardCompact F (r + t + 2)) (m : FullLevi F (blockShape r t)),
      ‖((leviHalfCharacter F (blockShape r t) m : ℂˣ) : ℂ)⁻¹ *
          φ ((blockShape r t).leviEmbedding (Adeles F) m * k.val)‖ ≤
        C * pairWeight r t β₁ β₂ m)
    (s : ℂ) (hs : blockSwapConvergenceThreshold F r t β₁ β₂ < s.re)
    (g : standardCompact F (r + t + 2)) :
    Integrable (blockSwapTwistedKernel φ s g.val) (rectangleMeasure F (t + 1) (r + 1)) := by
  let b : ℝ := ((r + t + 2 : ℕ) : ℝ) / 2 + β₁ - β₂
  let e : ℝ := s.re + b
  let d : ℝ := Module.finrank ℝ (RankinSelbergGlobal.EqualAnalytic.ArchRow F ((t + 1) * (r + 1)))
  let D : ℝ := ((t + 1) * (r + 1) : ℕ)
  change max d (D + 1) - b < s.re at hs
  have hd : d < e := by
    have := le_max_left d (D + 1)
    dsimp [e]
    linarith
  have hD : D + 1 < e := by
    have := le_max_right d (D + 1)
    dsimp [e]
    linarith
  have he : 0 ≤ e := (show 0 ≤ d by exact Nat.cast_nonneg _).trans hd.le
  have hexp : s.re + ((r + t + 2 : ℕ) : ℝ) / 2 + β₁ - β₂ = e := by
    dsimp [e, b]
    ring
  let M : ℝ := C * ((((t + 2).factorial : ℝ) ^ Module.finrank ℚ F) ^ e * 2 ^ e)
  have hM : 0 ≤ M := mul_nonneg hC (by positivity)
  have hkernel (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :
      ‖blockSwapTwistedKernel φ s g.val Y‖ ≤ M * majorant e Y := by
    obtain ⟨p, k, hk, hpk⟩ := exists_parabolic_factor' F r t
      (openCellWeyl F r t * openCellUnipotent F r t Y)
    let m := (blockShape r t).leviProjection (Adeles F) p
    let k' : standardCompact F (r + t + 2) := ⟨k, hk⟩ * g
    have hg : openCellWeyl F r t * openCellUnipotent F r t Y * g.val = p.val * k'.val := by
      change _ = p.val * (k * g.val)
      rw [← hpk, mul_assoc]
    rw [blockSwapTwistedKernel, hg, parabolic_eq_unipotent_mul_levi p, mul_assoc,
      twisted_unipotent_mul hφ s _ (unipotentPart_mem p), twisted_levi_mul_eq, norm_mul]
    refine (mul_le_mul_of_nonneg_left (hbound k' m) (norm_nonneg _)).trans ?_
    have hdet := absDet_leviFst_mul_leviSnd hk hpk
    rw [mul_left_comm, norm_levFactor_mul_pairWeight s β₁ β₂ _ hdet, hexp]
    simpa only [M, mul_assoc] using
      mul_le_mul_of_nonneg_left (rpow_neg_absDet_le_majorant hk hpk he) hC
  let μ := rectangleMeasure F (t + 1) (r + 1)
  have : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
  have : LocallyCompactSpace (Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :=
    inferInstanceAs (LocallyCompactSpace (Fin (t + 1) → Fin (r + 1) → Adeles F))
  refine ⟨(continuous_blockSwapTwistedKernel hφ s g.val).aestronglyMeasurable, ?_⟩
  calc ∫⁻ Y, ‖blockSwapTwistedKernel φ s g.val Y‖ₑ ∂μ
      ≤ ∫⁻ Y, ENNReal.ofReal M * ENNReal.ofReal (majorant e Y) ∂μ := by
        refine lintegral_mono fun Y => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul hM]
        exact ENNReal.ofReal_le_ofReal (hkernel Y)
    _ = ENNReal.ofReal M * ∫⁻ Y, ENNReal.ofReal (majorant e Y) ∂μ :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lintegral_majorant_lt_top μ hd hD)

/-- A cuspidal-pair section admits a right half-plane of absolute convergence for the
ordinary block-swap integral at every standard compact point. -/
theorem exists_integrable_blockSwapTwistedKernel (hφ : IsSection T T' φ) :
    ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → ∀ g : standardCompact F (r + t + 2),
      Integrable (blockSwapTwistedKernel φ s g.val) (rectangleMeasure F (t + 1) (r + 1)) := by
  obtain ⟨β₁, β₂, C, hC, hbound⟩ := exists_slice_bound hφ
  exact ⟨blockSwapConvergenceThreshold F r t β₁ β₂,
    integrable_blockSwapTwistedKernel_of_slice_bound hφ hC hbound⟩

end Langlands.Global.GeneralLinearResidual
