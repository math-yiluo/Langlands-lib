import Langlands.Covering.KazhdanPatterson.KPJointLineTruncation

/-! # Normalization of mixed word operators in the cutoff formula -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace Real
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {I W : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {v : I → ℝ → W → Pair}
local notation "Words" => List (W × ℕ × ℤ)
local notation "σ" => (Measure.count.prod volume : Measure (I × ℝ))
local notation "H" => Lp ℂ 2 μ
local notation "E" => Lp ℂ 2 σ

/-- A common pair of transforms for the normalized word operators. The density
`p` represents the product of their local rows on each cutoff. -/
structure ScaledLineRows (hv : ∀ i w, UnitaryLine fun t => v i t w)
    (s : Words → ℂ) (T : Words → H →L[ℂ] H) (D : ℝ → Set X) (p : X × I × ℝ → ℂ) where
  A : H →L[ℂ] E
  C : H →L[ℂ] E
  u : X → E
  w : X → E
  left : HasLocalRow A u
  right : HasLocalRow C w
  factor : ∀ l, s l • T l = A.adjoint ∘L unitaryWordMultiplier hv l ∘L C
  left_sq : ∀ R, MemLp u 2 (μ.restrict (D R))
  right_sq : ∀ R, MemLp w 2 (μ.restrict (D R))
  measurable : ∀ R, AEStronglyMeasurable p ((μ.restrict (D R)).prod σ)
  product : ∀ R, ∀ᵐ x ∂μ.restrict (D R), ∀ᵐ y ∂σ, p (x,y) = w x y * conj (u x y)

namespace ScaledLineRows
variable {hv : ∀ i w, UnitaryLine fun t => v i t w} {s : List (W × ℕ × ℤ) → ℂ}
    {T : List (W × ℕ × ℤ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    {D : ℝ → Set X} {p : X × I × ℝ → ℂ} (F : ScaledLineRows hv s T D p)

include F in
theorem integrable (R : ℝ) : Integrable p ((μ.restrict (D R)).prod σ) :=
  integrable_line_product (F.left_sq R) (F.right_sq R) (F.measurable R) (F.product R)

theorem pairing (l : Words) (z : H) :
    inner ℂ z ((s l • T l) z) = inner ℂ (F.A z) (unitaryWordMultiplier hv l (F.C z)) := by
  rw [F.factor, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]

variable [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]

include F in
/-- The normalization can be taken outside the integral even though the cell
limit defining the diagonal need not exist for a general bounded operator. -/
theorem integral (B : PeriodCells X) (R : ℝ) (l : Words) (hs : s l ≠ 0) :
    s l * (∫ x in D R, B.diagonal (T l) x ∂μ) =
      lineSum (fun i t => word l (v i t) * ∫ x in D R, p (x,i,t) ∂μ) := by
  let f := fun y : E × E => inner ℂ y.1 (unitaryWordMultiplier hv l y.2)
  have hf : Continuous f := continuous_fst.inner ((unitaryWordMultiplier hv l).continuous.comp continuous_snd)
  have h₁ := B.diagonal_of_pairing F.left F.right hf (F.pairing l)
  have h₂ := B.diagonal_of_pairing F.left F.right (T := T l)
      (p := fun y => (s l)⁻¹ * f y) (continuous_const.mul hf) (by
    intro z
    change _ = (s l)⁻¹ * inner ℂ (F.A z) (unitaryWordMultiplier hv l (F.C z))
    rw [← F.pairing, smul_apply, inner_smul_right, inv_mul_cancel_left₀ hs])
  rw [← B.integral_diagonal_line hv F.left F.right (F.left_sq R) (F.right_sq R)
    (F.measurable R) (F.product R) l (F.pairing l), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae h₁,ae_restrict_of_ae h₂] with x hx hy
  rw [hx, hy, mul_inv_cancel_left₀ hs]

end ScaledLineRows

variable [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]
    {K : Type} [Field K] [NumberField K] {V : Finset (FinitePlace K)}
    {r : I → ℝ → {w // w ∉ V} → Pair} {a b c d : I → ℝ → ℂ}
    {p q : X × I × ℝ → ℂ} {D : ℝ → Set X}
    {s : List ({w // w ∉ V} × ℕ × ℤ) → ℂ}
    {T : List ({w // w ∉ V} × ℕ × ℤ) → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

/-- A single unweighted truncation expansion controls all normalized cell
integrals attached to the same two transforms. -/
theorem ScaledLineRows.spectralAsymptotic {hr : ∀ i w, UnitaryLine fun t => r i t w}
    (F : ScaledLineRows hr s T D p) (B : PeriodCells X) (hs : ∀ l, s l ≠ 0)
    (ho : Tendsto (fun R => μ (D R)ᶜ) atTop (𝓝 0)) (hq : Integrable q (μ.prod σ))
    (hc : IsPoleNumerator c) (hd : IsPoleNumerator d) (he : ∀ i, c i 0 = d i 0)
    (hz : ∀ i, c i 0 ≠ 0 → IsHeckePair V (r i 0))
    (hm : ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂volume, ∀ i,
      lineRowTruncation μ (D R) p q i t = 2 * R * a i t + b i t +
        π * pairedPole (c i) (d i) (R / π) t) :
    SpectralAsymptotic V 0 (fun R l => s l * ∫ x in D R, B.diagonal (T l) x ∂μ) := by
  simp_rw [fun R l => F.integral B R l (hs l)]
  exact spectralAsymptotic_of_lineTruncation hr ho F.integrable hq hc hd he hz hm

end Langlands.KazhdanPatterson.RankTwoMoments
