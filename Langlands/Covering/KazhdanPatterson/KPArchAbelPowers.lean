import Langlands.Covering.KazhdanPatterson.KPArchAbelTransform
import Langlands.Covering.KazhdanPatterson.KPArchRadialTest
import Langlands.Analysis.SphericalConvolutionPowers

/-! # Matching positive convolution powers by the complex Abel transform -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.KPArchRadial
open Langlands.Archimedean Langlands.Analysis Langlands.Hecke
open MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.Operator CompactlySupported

variable {k n : ℕ}
local notation "G" => Langlands.GeneralLinear k ℂ
local notation "K" => unitaryCompact ℂ k
local notation "A" => Fin k → ℝ
local notation "U" => Matrix.unitaryGroup (Fin k) ℂ
local notation "Mat" => Matrix (Fin k) (Fin k) ℂ

/-- Left and right invariance under the unitary subgroup. -/
def BiUnitary (F : G → ℂ) : Prop :=
  (∀ g : G, ∀ u : K, F (g * u.val) = F g) ∧ (∀ g : G, ∀ u : K, F (u.val * g) = F g)

private theorem biUnitary_restrict {F : Mat → ℂ}
    (h : ∀ T : Mat, IsUnit T → ∀ L R : U, F (L.val * T * R.val) = F T) :
    BiUnitary (k := k) (fun g => F g.val) := by
  constructor <;> intro g u
  · simpa only [Submonoid.coe_one, one_mul, Units.val_mul] using
      h g.val g.isUnit 1 ⟨u.val.val, u.property⟩
  · simpa only [Submonoid.coe_one, mul_one, Units.val_mul] using
      h g.val g.isUnit ⟨u.val.val, u.property⟩ 1

section
variable (k)

theorem hasCompactSupport_radialCutoff_group (hn : 0 < n) (C : ℝ) :
    HasCompactSupport (fun g : G => radialCutoff n C g.val) := by
  have hp : 0 < (max C 1)⁻¹ := by positivity
  have hc : IsCompact ((fun g : G => g.val) ⁻¹' singularBox k (max C 1)⁻¹ (max C 1)) :=
    Units.isOpenEmbedding_val.isEmbedding.isInducing.isCompact_preimage'
      (isCompact_singularBox k hp _) (fun _ h => isUnit_of_mem_singularBox hp h)
  exact HasCompactSupport.of_support_subset_isCompact hc fun _ h => support_radialCutoff k hn C h

/-- The test on the group evaluated before the power map on diagonal classes. -/
def radialSource (hn : 0 < n) (C : ℝ) : C_c(G, ℂ) where
  toFun g := weightedRadialCutoff n C g.val
  continuous_toFun := (contDiff_weightedRadialCutoff k hn C).continuous.comp Units.continuous_val
  hasCompactSupport' := HasCompactSupport.smul_left (f := fun g : G => normalizedWeight n g.val)
    (hasCompactSupport_radialCutoff_group k hn C)

/-- The test on the group evaluated after the power map on diagonal classes. -/
def radialTarget (C : ℝ) : C_c(G, ℂ) where
  toFun g := radialCutoff 1 C g.val
  continuous_toFun := (contDiff_radialCutoff k one_pos C).continuous.comp Units.continuous_val
  hasCompactSupport' := hasCompactSupport_radialCutoff_group k one_pos C

theorem biUnitary_radialSource (hn : 0 < n) (C : ℝ) :
    BiUnitary (radialSource k hn C) :=
  biUnitary_restrict (F := weightedRadialCutoff n C) fun _ h => weightedRadialCutoff_mul_unitary hn C h

theorem biUnitary_radialTarget (C : ℝ) : BiUnitary (radialTarget k C) :=
  biUnitary_restrict (F := radialCutoff 1 C) fun _ h => radialCutoff_mul_unitary 1 C h

end

theorem abelTransform_radialSource (hn : 0 < n) (C : ℝ) (t : A) :
    abelTransform (radialSource k hn C) t = abelTransform (radialTarget k C) ((n : ℝ) • t) := by
  change abelTransform (fun g => weightedRadialCutoff n C g.val) t =
    abelTransform (fun g => radialCutoff 1 C g.val) ((n : ℝ) • t)
  have he : expDiagonal ((n : ℝ) • t) = expDiagonal t ^ n := by
    ext i
    simp [expDiagonal, Real.exp_nat_mul]
  rw [abelTransform_restrict, abelTransform_restrict, he,
    abelIntegral_weightedRadialCutoff hn C (expDiagonal_ne_zero t)]

variable [MeasurableSpace (Langlands.GeneralLinear k ℂ)]
  [BorelSpace (Langlands.GeneralLinear k ℂ)] (μ : Measure (Langlands.GeneralLinear k ℂ)) [IsHaarMeasure μ]

private instance : SecondCountableTopology G :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

local notation "PowTest" => compactlySupportedMulConvolutionPowers μ

theorem BiUnitary.convolution {F H : G → ℂ} (hf : BiUnitary F) (hh : BiUnitary H) :
    BiUnitary (convolutionIntegral μ F H) := by
  constructor <;> intro g u <;> unfold convolutionIntegral
  · simp only [← mul_assoc, hh.1]
  · rw [← integral_mul_left_eq_self (fun y : G => F y * H (y⁻¹ * (u.val * g))) u.val]
    simp only [hf.2, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem BiUnitary.powers {F : C_c(G, ℂ)} (hf : BiUnitary F) (j : ℕ) :
    BiUnitary (PowTest F j) := by
  induction j with
  | zero => exact hf
  | succ j ih => exact hf.convolution μ ih

/-- Index `j` means `j+1` factors. Each convolution introduces one inverse
Jacobian of dilation by `n` on the log diagonal. -/
theorem abelTransform_powers (hn : 0 < n) {F H : C_c(G, ℂ)}
    (hf : BiUnitary F) (hh : BiUnitary H)
    (he : ∀ t : A, abelTransform F t = abelTransform H ((n : ℝ) • t)) (j : ℕ) (t : A) :
    abelTransform (PowTest F j) t = ((n : ℂ) ^ k)⁻¹ ^ j *
      abelTransform (PowTest H j) ((n : ℝ) • t) := by
  obtain ⟨c,_,hc⟩ := exists_abelTransform_convolution μ
  have hconv (f : C_c(G, ℂ)) (hf : BiUnitary f) (i : ℕ) (s : A) :
      abelTransform (PowTest f (i+1)) s = (c : ℂ) *
        ∫ r, abelTransform f r * abelTransform (PowTest f i) (s-r) :=
    hc f (PowTest f i) f.continuous f.hasCompactSupport (PowTest f i).continuous
      (PowTest f i).hasCompactSupport hf.1 (hf.powers μ i).2 s
  induction j generalizing t with
  | zero => rw [pow_zero, one_mul]; exact he t
  | succ j ih =>
    rw [hconv F hf, hconv H hh]
    let b := fun s : A => abelTransform H s * abelTransform (PowTest H j) ((n : ℝ) • t - s)
    have hb (s : A) : abelTransform F s * abelTransform (PowTest F j) (t-s) =
        ((n : ℂ) ^ k)⁻¹ ^ j * b ((n : ℝ) • s) := by
      rw [he, ih, smul_sub]
      unfold b
      ring
    simp_rw [hb]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume b (n : ℝ)
      (hR := by positivity), Module.finrank_pi, Fintype.card_fin, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, pow_succ]
    unfold b
    ring

theorem abelTransform_radialSource_powers (hn : 0 < n) (C : ℝ) (j : ℕ) (t : A) :
    abelTransform (PowTest (radialSource k hn C) j) t = ((n : ℂ) ^ k)⁻¹ ^ j *
      abelTransform (PowTest (radialTarget k C) j) ((n : ℝ) • t) :=
  abelTransform_powers μ hn (biUnitary_radialSource k hn C) (biUnitary_radialTarget k C)
    (abelTransform_radialSource hn C) j t

end Langlands.KazhdanPatterson.KPArchRadial
