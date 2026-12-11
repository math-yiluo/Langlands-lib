import Langlands.BaseChange.Unitary.SimilitudeGlobalTests
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Diagonal Haar measure in the similitude trace normalization -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField _root_.Algebra
open Langlands.GroupScheme Langlands.Global.PositiveRealTorus
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

section Scalar

variable (k : Type) [Field k] [NumberField k]

local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "A" => intrinsicSubgroup k T
local notation "expA" => expCurve T e (fun _ : PUnit => (1 : ℝ))

private def diagonalLog (a : A) : ℝ :=
  (positiveLogCoordinateEquiv k T PUnit e a).toAdd PUnit.unit / (Module.finrank ℚ k : ℝ)

private theorem diagonalLog_exp (t : ℝ) : diagonalLog k (expA t) = t := by
  change Langlands.Global.AdelicGroupPoints.characterLog k (T).toGrp
    (full k PUnit T e (fun _ => expUnit (t * 1)))
    (coordinateCharacter k PUnit T e PUnit.unit) / (Module.finrank ℚ k : ℝ) = t
  rw [characterLog_full_coordinateCharacter, mul_one, log_expUnit,
    mul_div_cancel_left₀ _ (degree_pos k).ne']

private theorem diagonalExp_surjective : Function.Surjective expA := by
  intro a
  obtain ⟨x, hx⟩ := (mem_subgroup_iff k PUnit T e a.val).mp
    ((subgroup_eq_intrinsicSubgroup k PUnit T e).ge a.property)
  refine ⟨Real.log ((x PUnit.unit : ℝ≥0) : ℝ), Subtype.ext ?_⟩
  change full k PUnit T e (fun _ => expUnit (Real.log ((x PUnit.unit : ℝ≥0) : ℝ) * 1)) = a.val
  rw [← hx]
  congr 1
  funext i
  cases i
  rw [mul_one, expUnit_log]

private def diagonalExp : Multiplicative ℝ ≃ₜ* A where
  toFun t := expA t.toAdd
  invFun a := Multiplicative.ofAdd (diagonalLog k a)
  left_inv t := diagonalLog_exp k t.toAdd
  right_inv a := by
    obtain ⟨t, rfl⟩ := diagonalExp_surjective k a
    exact congrArg expA (diagonalLog_exp k t)
  map_mul' t s := expCurve_add T e (fun _ : PUnit => 1) t.toAdd s.toAdd
  continuous_toFun := continuous_expCurve T e (fun _ : PUnit => 1)
  continuous_invFun := (continuous_apply PUnit.unit |>.comp
    (positiveLogCoordinateEquiv k T PUnit e).continuous).div_const _

private local instance : MeasurableSpace (Multiplicative ℝ) :=
  inferInstanceAs (MeasurableSpace ℝ)

private local instance : BorelSpace (Multiplicative ℝ) := ⟨rfl⟩

private theorem diagonal_isHaar : (similitudeDiagonalHaar k).IsHaarMeasure := by
  let := positiveIsTopologicalGroup k T PUnit e
  let μ : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  let : μ.IsHaarMeasure :=
    { lt_top_of_isCompact := fun _ h => h.measure_lt_top (μ := (volume : Measure ℝ))
      map_mul_left_eq_self t :=
        Measure.IsAddLeftInvariant.map_add_left_eq_self (μ := (volume : Measure ℝ)) t.toAdd
      open_pos := fun _ h hs => (h.measure_pos (volume : Measure ℝ) hs).ne' }
  exact (diagonalExp k).isHaarMeasure_map μ

private theorem map_pow_diagonal (l : ℕ) (hl : 0 < l) :
    Measure.map (fun a : A => a ^ l) (similitudeDiagonalHaar k) =
      (l : ℝ≥0)⁻¹ • similitudeDiagonalHaar k := by
  let := positiveIsTopologicalGroup k T PUnit e
  have hexp := (continuous_expCurve T e (fun _ : PUnit => 1)).measurable
  have hpow : Measurable (fun a : A => a ^ l) := (continuous_id.pow l).measurable
  have hmul : Measurable ((l : ℝ) * ·) := (continuous_const.mul continuous_id).measurable
  have heq : (fun a : A => a ^ l) ∘ expA = expA ∘ ((l : ℝ) * ·) := by
    funext t
    change (diagonalExp k (Multiplicative.ofAdd t)) ^ l =
      diagonalExp k (Multiplicative.ofAdd ((l : ℝ) * t))
    rw [← map_pow]
    congr 1
    exact (nsmul_eq_mul l t)
  unfold similitudeDiagonalHaar
  rw [Measure.map_map hpow hexp, heq, ← Measure.map_map hexp hmul,
    Real.map_volume_mul_left (by exact_mod_cast hl.ne'), abs_of_nonneg (by positivity)]
  have hscalar : ENNReal.ofReal ((l : ℝ)⁻¹) = (((l : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
      (@ENNReal.ofReal_coe_nnreal ((l : ℝ≥0)⁻¹))
  rw [hscalar, ← Measure.coe_nnreal_smul, Measure.map_smul _ hexp.aemeasurable]

end Scalar

section Comparison

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "e" => splitTorus.gmIso (Spec (CommRingCat.of k))
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus
  D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L

/-- The diagonal scalar Haar comparisons for the two positive rational quotients. -/
theorem similitudeDiagonalHaarComparison
    (d : SimilitudeTraceNormalization k G iG) (d' : SimilitudeTraceNormalization k H iH) :
    SimilitudeDiagonalHaarComparison D d d' := by
  let := d.finiteIndex
  let := d'.finiteIndex
  let := positiveIsTopologicalGroup k T PUnit e
  let := positiveLocallyCompactSpace k T PUnit e
  let := positiveSecondCountableTopology k T PUnit e
  let := positiveHaarMeasure_isHaarMeasure k T PUnit e
  let := diagonal_isHaar k
  let μ := positiveHaarMeasure k T PUnit e
  let diagonal := similitudeDiagonalHaar k
  let c₀ := Measure.haarScalarFactor μ diagonal
  let cG := decompositionHaarScalar k G T iG d.injective PUnit e d.central
  let cH := decompositionHaarScalar k H T iH d'.injective PUnit e d'.central
  let ρG := normalizedPositiveHaarMeasure k G T iG d.injective PUnit e d.central
  let ρH := normalizedPositiveHaarMeasure k H T iH d'.injective PUnit e d'.central
  have hμ : μ = c₀ • diagonal := Measure.isMulLeftInvariant_eq_smul _ _
  have hc₀ : 0 < c₀ := Measure.haarScalarFactor_pos_of_isHaarMeasure _ _
  have hG : ρG = (c₀ / cG) • diagonal := by
    change cG⁻¹ • μ = (c₀ / cG) • diagonal
    rw [hμ, smul_smul, div_eq_mul_inv, mul_comm cG⁻¹ c₀]
  have hH : ρH = (c₀ / cH) • diagonal := by
    change cH⁻¹ • μ = (c₀ / cH) • diagonal
    rw [hμ, smul_smul, div_eq_mul_inv, mul_comm cH⁻¹ c₀]
  have hp := map_pow_diagonal k l D.cyclic.pos
  change Measure.map (fun a : intrinsicSubgroup k T => a ^ l) diagonal =
    (l : ℝ≥0)⁻¹ • diagonal at hp
  refine ⟨⟨c₀, hc₀, hμ, hG, hH⟩, hp, ?_⟩
  change Measure.map (fun a : intrinsicSubgroup k T => a ^ l) ρH =
    (cG / ((l : ℝ≥0) * cH)) • ρG
  have hpow : Measurable (fun a : intrinsicSubgroup k T => a ^ l) :=
    (continuous_id.pow l).measurable
  rw [hH, hG, Measure.map_smul _ hpow.aemeasurable, hp, smul_smul, smul_smul]
  have hl : (l : ℝ≥0) ≠ 0 := by exact_mod_cast D.cyclic.pos.ne'
  have hcG : cG ≠ 0 := (decompositionHaarScalar_pos k G T iG d.injective PUnit e d.central).ne'
  have hcH : cH ≠ 0 := (decompositionHaarScalar_pos k H T iH d'.injective PUnit e d'.central).ne'
  congr 1
  field_simp

end Comparison

end Langlands.BaseChange.Unitary
