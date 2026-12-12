import Langlands.Representation.Shahidi.EqualRankLowerCellConvergence
import Langlands.Representation.Shahidi.EqualRankMatrixCutoffs
import Langlands.HarmonicAnalysis.PointwiseTestAlgebra
import Langlands.Representation.RankinSelberg.SpectralRescaling

/-! # The common convergence domain of the exchange Mellin continuations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet GodementJacquet.Padic HarmonicAnalysis
open MeasureTheory RankinSelberg RankinSelberg.GLDeterminantDensity
open LocalFactor.PadicAbelian

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glMeasurable (d : ℕ) : MeasurableSpace (GeneralLinear d F.Carrier) := borel _
private local instance glBorel (d : ℕ) : BorelSpace (GeneralLinear d F.Carrier) := ⟨rfl⟩

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Row" => Fin (n + 1) → F.Carrier
local notation "Mat" => Matrix (Fin (n + 1)) (Fin (n + 1)) F.Carrier
local notation "abv" => normalizedAbsoluteValue T
local notation "q" => PadicField.TopologicalData.residueCardinality T
local notation "z" => Subtype.val (matrixUniformizer F n)

/-- Continuity and compact scalar support of a Mellin coefficient, with its
scalar under translation by the central uniformizer. -/
def HasExchangeMellinCoefficient (ω : ℂ) (f : G → ℂ) : Prop :=
  Continuous f ∧ (∀ g, f (z * g) = ω * f g) ∧
    ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ scalarSaturation C

set_option maxHeartbeats 3700000 in
/-- The exchange Mellin integral for a compact matrix test is represented by
one rational function throughout the central contraction domain. -/
theorem exists_equalRankMatrixMellinContinuation
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (ω : ℂ) (f : G → ℂ)
    (hf : HasExchangeMellinCoefficient F n ω f) (Φ : SchwartzBruhat Mat) :
    ∃ R : RatFunc ℂ, ∀ s : ℂ, ‖ω * determinantWeight abv z s‖ < 1 →
      Integrable (GodementJacquet.matrixIntegrand abv Φ s f) (equalRankExchangeHaar F n μ) ∧
      RationalEvaluation.RegularAt R (spectralPoint q s) ∧
      (∫ g, GodementJacquet.matrixIntegrand abv Φ s f g ∂equalRankExchangeHaar F n μ) =
        RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R := by
  obtain ⟨hcont, hcov, C, hC, hS⟩ := hf
  have hz := matrixUniformizer_det_abs_lt_one F n
  obtain ⟨A, hA⟩ := exists_laurent_matrixIntegral_quotient F z hz ω Φ f hcont hcov C hC hS
  obtain ⟨a, _, ha⟩ := padic_exists_weightedRestriction_eq_generalLinearHaar F T n μ
  change equalRankExchangeHaar F n μ = a • generalLinearHaar F.Carrier n at ha
  let D := matrixGeometricDenominator F z ω
  let R₀ := laurentToRatFunc A / laurentToRatFunc D
  let R₁ := RatFunc.C (a : ℂ) * R₀
  let u := spectralShiftUnit q (T).residueCardinality_gt_one (-jpssShift n)
  let R := rationalRescale u R₁
  refine ⟨R, fun s hs => ?_⟩
  let t := s - jpssShift n
  let x := spectralUnit (Nat.zero_lt_one.trans (T).residueCardinality_gt_one) t
  have ht : t + jpssShift n = s := sub_add_cancel _ _
  have hA' := hA t
  rw [ht] at hA'
  obtain ⟨hi, hI⟩ := hA' hs
  have hDe : RatFunc.eval (RingHom.id ℂ) (x : ℂ) (laurentToRatFunc D) =
      1 - ω * determinantWeight abv z s := by
    rw [eval_laurentToRatFunc]
    have h := laurentEval_matrixGeometricDenominator F z ω t
    rwa [ht] at h
  have hDe₀ : RatFunc.eval (RingHom.id ℂ) (x : ℂ) (laurentToRatFunc D) ≠ 0 := by
    rw [hDe]
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hs
    exact (lt_irrefl _ hs)
  have hreg₀ : RationalEvaluation.RegularAt R₀ (x : ℂ) := by
    simpa only [R₀, div_eq_mul_inv] using
      RationalEvaluation.RegularAt.mul (laurentToRatFunc_regular x A)
        (RationalEvaluation.RegularAt.inv hDe₀)
  have hregC : RationalEvaluation.RegularAt (RatFunc.C (a : ℂ)) (x : ℂ) := by
    simp [RationalEvaluation.RegularAt]
  have hx : (u : ℂ) * spectralPoint q s = (x : ℂ) := by
    rw [show (u : ℂ) = spectralPoint q (-jpssShift n) from coe_spectralShiftUnit _ _ _,
      ← spectralPoint_add (T).residueCardinality_gt_one]
    change spectralPoint q (s + -jpssShift n) = spectralPoint q (s - jpssShift n)
    rw [sub_eq_add_neg]
  have hreg₁ : RationalEvaluation.RegularAt R₁ ((u : ℂ) * spectralPoint q s) := by
    rw [hx]
    exact RationalEvaluation.RegularAt.mul hregC hreg₀
  refine ⟨?_, rationalRescale_denom_ne_zero _ _ _ hreg₁, ?_⟩
  · rw [ha]
    exact hi.smul_measure_nnreal
  · rw [rationalRescale_eval _ _ _ hreg₁, hx]
    change (∫ g, GodementJacquet.matrixIntegrand abv Φ s f g ∂equalRankExchangeHaar F n μ) =
      RatFunc.eval (RingHom.id ℂ) (x : ℂ) (RatFunc.C (a : ℂ) * R₀)
    rw [RationalEvaluation.eval_mul hregC hreg₀, RatFunc.eval_C, RingHom.id_apply, ha,
      integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    change (a : ℂ) * GodementJacquet.Padic.matrixIntegral F Φ s f =
      (a : ℂ) * RatFunc.eval (RingHom.id ℂ) (x : ℂ) (laurentToRatFunc A / laurentToRatFunc D)
    rw [hI, RationalEvaluation.eval_div (laurentToRatFunc_regular x A) hDe₀,
      hDe, eval_laurentToRatFunc]

private def matrixRowTest (d : ℤ) (Φ : SchwartzBruhat Row) : SchwartzBruhat Mat := by
  let L := jacquetMatrixLattice F r r d
  have hL : IsCompact (L : Set Mat) := jacquetMatrixLattice_isCompact F r r d
  let χ := Hecke.TestFunction.characteristic ⟨hL.isClosed, L.isOpen⟩ hL
  have hrow : Continuous (fun X : Mat => X (Fin.last n)) :=
    continuous_apply (Fin.last n)
  exact ⟨fun X => χ X * Φ (X (Fin.last n)),
    χ.locallyConstant.mul (Φ.locallyConstant.comp_continuous hrow),
    χ.hasCompactSupport.mul_right⟩

set_option maxHeartbeats 2800000 in
/-- A compact last-row test yields the same common domain for the rational
continuation, by cutting the remaining entries on the compact scalar cover. -/
theorem exists_equalRankRowMellinContinuation
    (μ : Measure Mat) [μ.IsAddHaarMeasure] (ω : ℂ) (f : G → ℂ)
    (hf : HasExchangeMellinCoefficient F n ω f) (Φ : SchwartzBruhat Row) :
    ∃ R : RatFunc ℂ, ∀ s : ℂ, ‖ω * determinantWeight abv z s‖ < 1 →
      Integrable (fun g : G => f g * determinantWeight abv g s * Φ (lastRow g))
        (equalRankExchangeHaar F n μ) ∧
      RationalEvaluation.RegularAt R (spectralPoint q s) ∧
      (∫ g : G, f g * determinantWeight abv g s * Φ (lastRow g) ∂equalRankExchangeHaar F n μ) =
        RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R := by
  obtain ⟨C, hC, hS⟩ := hf.2.2
  obtain ⟨d, hd⟩ := exists_jacquetMatrixLattice_of_lastRow F C hC
    (tsupport (Φ : Row → ℂ)) Φ.hasCompactSupport
  let L := jacquetMatrixLattice F r r d
  let Φₘ := matrixRowTest F n d Φ
  have he (s : ℂ) : GodementJacquet.matrixIntegrand abv Φₘ s f =
      fun g : G => f g * determinantWeight abv g s * Φ (lastRow g) := by
    funext g
    change ((L : Set Mat).indicator (fun _ => (1 : ℂ)) g.val * Φ (lastRow g)) *
      f g * determinantWeight abv g s = _
    by_cases hg : g.val ∈ L
    · rw [Set.indicator_of_mem hg, one_mul]
      ring
    · rw [Set.indicator_of_notMem hg, zero_mul, zero_mul, zero_mul]
      by_cases hfg : f g = 0
      · simp [hfg]
      · have hΦ : Φ (lastRow g) = 0 := by
          by_contra hn
          exact hg (hd g (hS hfg) (subset_tsupport _ hn))
        simp [hΦ]
  obtain ⟨R, hR⟩ := exists_equalRankMatrixMellinContinuation F n μ ω f hf Φₘ
  exact ⟨R, fun s hs => he s ▸ hR s hs⟩

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

theorem equalRankExchangeMellinKernel_eq_product (s : ℂ) (ℓ₁ : V₁ →ₗ[ℂ] ℂ)
    (ℓ₂ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂) (g : G) :
    equalRankExchangeMellinKernel F n π₁ π₂ s ℓ₁ ℓ₂ v₁ v₂ g =
      equalRankCoefficientProduct F n π₁ π₂ ℓ₁ ℓ₂ v₁ v₂ g * determinantWeight abv g s := by
  simp only [equalRankExchangeMellinKernel, equalRankCoefficientProduct,
    PadicField.TopologicalData.determinantComplexPower_apply,
    PadicField.TopologicalData.determinantNorm_coe, determinantWeight, normalizedAbsoluteValue_apply]
  change ((T).normalizedAbs g.val.det : ℂ) ^ s * ℓ₁ (π₁ g v₁) * ℓ₂ (π₂ g⁻¹ v₂) = _
  ring

set_option maxHeartbeats 2600000 in
/-- The exchange coefficient has the central ratio from the two central
characters and a compact scalar cover from the supercuspidal second block. -/
theorem hasExchangeMellinCoefficient_of_supercuspidal (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hsc : GeneralLinear.IsSupercuspidal π₂) (hirr : π₂.IsIrreducible)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (L₂ : SmoothDual π₂) (v₁ : V₁) (v₂ : V₂)
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂) :
    HasExchangeMellinCoefficient F n
      ((ω₁ (uniformizerUnit T) : ℂ) * (ω₂ (uniformizerUnit T) : ℂ)⁻¹)
      (equalRankCoefficientProduct F n π₁ π₂ ℓ₁ L₂.val v₁ v₂) := by
  let := (T).generalLinearTopologicalGroup r
  let a := biSmoothCoefficient π₂ L₂ (⟨v₂, hπ₂ v₂⟩ : smoothVectors π₂)
  have ha : a ∈ biSmoothMatrixCoefficients π₂ :=
    Submodule.subset_span ⟨L₂, ⟨v₂, hπ₂ v₂⟩, rfl⟩
  obtain ⟨_, _, hsupport⟩ := exists_centralCharacter_compactScalarSupport T π₂ hsc hirr
  obtain ⟨haCont, _, C, hC, hCS⟩ := hsupport ⟨a, ha⟩
  have hcont : Continuous (equalRankCoefficientProduct F n π₁ π₂ ℓ₁ L₂.val v₁ v₂) :=
    (matrixCoefficient_isLocallyConstant π₁ ℓ₁ v₁ (hπ₁ v₁)).continuous.mul
      (haCont.comp continuous_inv)
  let ϖ := uniformizerUnit T
  refine ⟨hcont, ?_, (fun g : G => g⁻¹) '' C, hC.image continuous_inv, ?_⟩
  · intro g
    change ℓ₁ (π₁ (scalar ϖ * g) v₁) * L₂.val (π₂ ((scalar ϖ * g)⁻¹) v₂) =
      ((ω₁ ϖ : ℂ) * (ω₂ ϖ : ℂ)⁻¹) * (ℓ₁ (π₁ g v₁) * L₂.val (π₂ g⁻¹ v₂))
    have he : g⁻¹ * (scalar ϖ : G)⁻¹ = scalar ϖ⁻¹ * g⁻¹ := by
      rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute]
    rw [mul_inv_rev, he]
    simp only [map_mul, Module.End.mul_apply]
    rw [hω₁ ϖ, hω₂ ϖ⁻¹]
    simp only [map_smul, smul_eq_mul, map_inv, Units.val_inv_eq_inv_val]
    ring
  · intro g hg
    have hne : a g⁻¹ ≠ 0 := fun h => hg (mul_eq_zero_of_right _ h)
    obtain ⟨u, k, hk, hgk⟩ := hCS hne
    refine ⟨u⁻¹, k⁻¹, ⟨k, hk, rfl⟩, ?_⟩
    have he := congrArg Inv.inv hgk
    rw [inv_inv, mul_inv_rev, ← map_inv scalar, ← Matrix.GeneralLinearGroup.scalar_commute u⁻¹ k⁻¹] at he
    exact he

end Langlands.Shahidi
