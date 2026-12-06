import Langlands.Shimura.Unitary.HarrisBallIrreducibility
import Langlands.Shimura.Unitary.HarrisBallOrbitIntegral
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient

/-! # The norm-one orbit integral and weighted constant coefficients -/

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin r → ℂ)
local notation "B" => harrisNegativeBallSet r
local notation "G" => HarrisUnitaryGroup (r + 1) I d
local notation "K" => harrisUnitaryCompact (r + 1) I d
local notation "m" => ballUnitaryMatrix r d

/-- The preimage of the closed quarter ball under the orbit map is compact.
The reflection section identifies it with the image of the quarter ball times
the compact origin stabilizer. -/
theorem isCompact_ballUnitaryOrbitQuarter :
    IsCompact {g : G | harrisBallCoordinates (m g, 0) ∈ ballQuarterSet r} := by
  let : CompactSpace (ballQuarterSet r) := isCompact_iff_compactSpace.mp isCompact_ballQuarterSet
  let : CompactSpace K := compactSpace_harrisUnitaryCompact (r + 1) I d
  let s (z : ballQuarterSet r) : HarrisNegativeBall r := ⟨z.val, ballQuarterSet_subset z.property⟩
  let f (p : ballQuarterSet r × K) : G := harrisBallSection I d (s p.1) * p.2.val
  have hs : Continuous s :=
    continuous_subtype_val.subtype_mk fun z => ballQuarterSet_subset z.property
  have hf : Continuous f := (continuous_harrisBallSection.comp (hs.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)
  have he : Set.range f = {g : G | harrisBallCoordinates (m g, 0) ∈ ballQuarterSet r} := by
    ext g
    constructor
    · rintro ⟨⟨z, k⟩, rfl⟩
      have hk : (k : G) • harrisBallOrigin r = harrisBallOrigin r := by
        have he := congrArg (fun S : Subgroup G => k.val ∈ S)
          harrisUnitaryCompact_eq_ballStabilizer
        exact MulAction.mem_stabilizer_iff.mp (he.mp k.property)
      change ((harrisBallSection I d (s z) * (k : G)) • harrisBallOrigin r).val ∈ ballQuarterSet r
      rw [mul_smul, hk, harrisBallSection_smul_origin]
      exact z.property
    · intro hg
      let z := g • harrisBallOrigin r
      let k := (harrisBallSection I d z)⁻¹ * g
      have hk : k ∈ K := by
        rw [harrisUnitaryCompact_eq_ballStabilizer, MulAction.mem_stabilizer_iff]
        change ((harrisBallSection I d z)⁻¹ * g) • harrisBallOrigin r = _
        calc
          _ = (harrisBallSection I d z)⁻¹ • z := mul_smul _ _ _
          _ = (harrisBallSection I d z)⁻¹ • harrisBallSection I d z • harrisBallOrigin r :=
            congrArg _ (harrisBallSection_smul_origin z).symm
          _ = _ := inv_smul_smul _ _
      refine ⟨(⟨z.val, hg⟩, ⟨k, hk⟩), ?_⟩
      exact mul_inv_cancel_left _ _
  rw [← he]
  exact isCompact_range hf

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable (W : BallSectionWeight r F) (τ : BallLeviAction r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))

local notation "L²" => Lp F 2 (ballMeasure r)
local notation "P" => ballPolynomialSpace W
local notation "π" => ballUnitaryPolynomialAction W τ hτ hW (d := d)

private theorem ballEvaluateAt_eq_section (z : HarrisNegativeBall r) (φ : L²) :
    ballEvaluateAt W τ hW z φ =
      ballEvaluateOrigin W τ hW (ballUnitaryAction PUnit.unit τ (harrisBallSection PUnit PUnit.unit z) φ) := by
  let g := harrisBallSection PUnit PUnit.unit z
  have he : ballUnitaryMatrix r PUnit.unit g = ballReflection z.val := by
    change harrisUnitaryMatrix g PUnit.unit = _
    rw [harrisUnitaryMatrix_harrisBallSection, harrisBallSectionMatrices_self]
  let J := signatureMatrix (r + 1) r
  let eval (a : {a : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ // star a * J * a = J}) :=
    ballEvaluateOrigin W τ hW (ballInducedOperator τ.stabilizerAction a.property φ)
  change eval ⟨ballReflection z.val, ballReflection_preserves z.property⟩ =
    eval ⟨ballUnitaryMatrix r PUnit.unit g, harrisUnitaryMatrix_preserves_signature g⟩
  exact congrArg eval (Subtype.ext he.symm)

/-- Evaluation is continuous in the interior ball coordinate. -/
theorem continuous_ballEvaluateAt (φ : L²) :
    Continuous (fun z : HarrisNegativeBall r => ballEvaluateAt W τ hW z φ) := by
  have he := funext fun z => ballEvaluateAt_eq_section W τ hW z φ
  rw [he]
  have hpair : Continuous (fun z : HarrisNegativeBall r => (harrisBallSection PUnit PUnit.unit z, φ)) :=
    continuous_harrisBallSection.prodMk continuous_const
  have haction := (continuous_ballUnitaryAction τ (d := PUnit.unit)).comp hpair
  exact (ballEvaluateOrigin W τ hW).continuous.comp haction

variable [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableMul₂ (HarrisUnitaryGroup (r + 1) I d)]
  [MeasurableInv (HarrisUnitaryGroup (r + 1) I d)]

private theorem eLpNorm_two_eq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {f : X → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (2⁻¹ : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hf]
  simp

variable [Nontrivial F] (hirr : τ.IsIrreducibleOnStabilizer)
variable (μ : Measure (HarrisUnitaryGroup (r + 1) I d))
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ]

include hirr in
/-- The `L²` seminorm of translated origin evaluation is the square root of
the orbit constant times the norm of the vector. -/
theorem eLpNorm_ballEvaluateOrigin_translates (φ : P) :
    eLpNorm (fun g : G => ballEvaluateOrigin W τ hW (π g φ).val) 2 μ =
      ballOrbitConstant μ m ^ (2⁻¹ : ℝ) * ‖φ‖ₑ := by
  classical
  let : MeasurableSpace F := borel F
  let : BorelSpace F := ⟨rfl⟩
  have hψ : Measurable (ballPointValues W τ hW φ.val) := by
    unfold ballPointValues
    exact (continuous_ballEvaluateAt W τ hW φ.val).measurable.dite measurable_const
      (isOpen_harrisNegativeBallSet r).measurableSet
  have hmeas : AEStronglyMeasurable (fun g : G => ballEvaluateOrigin W τ hW (π g φ).val) μ :=
    ((ballEvaluateOrigin W τ hW).continuous.comp (continuous_subtype_val.comp
      ((continuous_ballUnitaryPolynomialAction (d := d) W τ hτ hW).comp
        (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
  have hnorm (g : G) : ‖ballEvaluateOrigin W τ hW (π g φ).val‖ =
      ‖ballPointValues W τ hW φ.val (harrisBallCoordinates (m g⁻¹, 0))‖ := by
    rw [map_inv_eq_matrix_inv]
    exact norm_ballEvaluateOrigin_induced W τ hW hirr hτ (harrisUnitaryMatrix_preserves_signature g)
      φ.property
  have htrans (z : V) (hz : z ∈ B) : ∃ g : G, harrisBallCoordinates (m g, 0) = z :=
    ⟨harrisBallSection I d ⟨z, hz⟩, congrArg Subtype.val (harrisBallSection_smul_origin ⟨z, hz⟩)⟩
  have hnormₑ (g : G) : ‖ballEvaluateOrigin W τ hW (π g φ).val‖ₑ =
      ‖ballPointValues W τ hW φ.val (harrisBallCoordinates (m g⁻¹, 0))‖ₑ := by
    simpa only [ofReal_norm] using congrArg ENNReal.ofReal (hnorm g)
  rw [eLpNorm_two_eq hmeas]
  simp_rw [hnormₑ]
  rw [lintegral_ballOrbit_inv_eq μ m harrisUnitaryMatrix_preserves_signature
    (fun i j => ((continuous_apply j).comp ((continuous_apply i).comp
      continuous_ballUnitaryMatrix)).measurable) htrans (hψ.enorm.pow_const _)]
  rw [lintegral_congr_ae ((ballPointValues_ae_eq W τ hW hirr hτ φ.property).mono
      (fun z hz => by rw [hz])), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← eLpNorm_two_eq (Lp.aestronglyMeasurable φ.val), ← Lp.enorm_def]
  rfl

/-- A bound for the coefficient seminorm per unit norm of the second vector. -/
def ballConstantCoefficientBound (v : F) : ℝ≥0∞ :=
  (‖ballPolynomialConstant W v‖ₑ *
    ‖(ballWeightedConstantsEquiv W τ hW).toContinuousLinearMap‖ₑ) *
    ballOrbitConstant μ m ^ (2⁻¹ : ℝ)

omit [BorelSpace G] [MeasurableMul₂ G] [MeasurableInv G] [Nontrivial F]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [SFinite μ] in
theorem ballConstantCoefficientBound_lt_top [IsFiniteMeasureOnCompacts μ] (v : F) :
    ballConstantCoefficientBound W τ hW μ v < ⊤ := by
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top enorm_lt_top) ?_
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
    (ballOrbitConstant_lt_top μ m isCompact_ballUnitaryOrbitQuarter).ne

include hirr in
/-- Coefficients against weighted constants have a uniform `L²` bound. -/
theorem eLpNorm_ballPolynomialConstant_coeff (v : F) (φ : P) :
    eLpNorm (fun g : G => ⟪ballPolynomialConstant W v, π g φ⟫_ℂ) 2 μ ≤
      ballConstantCoefficientBound W τ hW μ v * ‖φ‖ₑ := by
  let c := ballPolynomialConstant W v
  let f (g : G) := ballEvaluateOrigin W τ hW (π g φ).val
  have hpair : Continuous (fun g : G => (g, φ)) := continuous_id.prodMk continuous_const
  have hφ := (continuous_ballUnitaryPolynomialAction (d := d) W τ hτ hW).comp hpair
  have hcoeff : Continuous fun g : G => ⟪c, π g φ⟫_ℂ := continuous_const.inner hφ
  let L := (ballWeightedConstantsEquiv W τ hW).toContinuousLinearMap
  let C : ℂ := Complex.ofReal (‖c‖ * ‖L‖)
  have hC : ‖C‖ = ‖c‖ * ‖L‖ := by
    dsimp only [C]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hCₑ : ‖C‖ₑ = ‖c‖ₑ * ‖L‖ₑ := by
    simpa only [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg c)] using congrArg ENNReal.ofReal hC
  calc
    _ ≤ eLpNorm (C • f) 2 μ := by
      apply eLpNorm_mono_enorm hcoeff.aestronglyMeasurable
      intro g
      change ‖⟪c, π g φ⟫_ℂ‖ₑ ≤ ‖C • f g‖ₑ
      rw [ballPolynomialConstant_inner W τ hW]
      have hle : ‖⟪c, ballPolynomialConstant W (f g)⟫_ℂ‖ ≤ ‖C • f g‖ := by
        rw [norm_smul, hC, mul_assoc]
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg c))
      simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hle
    _ = _ := by
      rw [eLpNorm_const_smul, hCₑ, eLpNorm_ballEvaluateOrigin_translates W τ hτ hW hirr μ φ,
        ballConstantCoefficientBound]
      simp only [c, L, mul_assoc]

end Langlands.Shimura
