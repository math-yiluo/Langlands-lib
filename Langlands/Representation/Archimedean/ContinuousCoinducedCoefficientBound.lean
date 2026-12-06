import Langlands.Representation.Archimedean.ContinuousCoinducedHilbertCompletion
import Langlands.Representation.Archimedean.ModularIwasawaAveraging

/-! # Spherical coefficient bounds for continuous coinduction -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Archimedean

open ContRepresentation Langlands.HarishChandraSchwartz Langlands.QuotientIntegration
open Langlands.Analysis.TemperedComponent
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P K : Subgroup G} [LocallyCompactSpace P]
  (hPK : IsIwasawaPair P K) (hP : IsClosed (P : Set G))

local notation "δ" => (modularCharacter (G := P)).toHomUnits
local notation "w" => modularIwasawaWeight hPK

private theorem weight_nonneg (x : G) : 0 ≤ w x := iwasawaWeight_nonneg x

variable [CompactSpace K]

include hP in
private theorem modularCharacter_units_eq_one (p : P) (hp : p.val ∈ K) : δ p = 1 :=
  Units.ext (modularCharacter_eq_one_of_mem_compact_intersection hP
    (isCompact_iff_compactSpace.mpr inferInstance) p hp)

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace P] [BorelSpace P]
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  (μP : Measure P) [μP.IsHaarMeasure]
  (b : C(G, ℝ≥0)) (hb : HasCompactSupport b)
  (hnorm : IsNormalizingFunction P μP.inv fun x => (b x : ℝ≥0∞))

local notation "Ξ" => xi hPK δ
local notation "ν" => normalizedHaar K

/-- The normalization relating the weighted ambient form to the
compact probability measure. -/
def coinducedModularMass : ℝ := ∫ x, (b x : ℝ) * w x ^ 2 ∂μG

set_option maxHeartbeats 600000 in
include hP hb hnorm in
/-- The weighted integral of a pair of scalar spherical sections is the
compact spherical function times a scalar independent of the translation. -/
theorem integral_modularIwasawaWeight_mul (g : G) :
    (∫ x, (b x : ℝ) * (w x * w (x * g)) ∂μG) = coinducedModularMass hPK μG b * Ξ g := by
  have hw : Continuous w :=
    continuous_modularIwasawaWeight hP (isCompact_iff_compactSpace.mpr inferInstance)
  let F : G → ℝ := fun x => w x * w (x * g)
  have hF : Continuous F := hw.mul (hw.comp (continuous_id.mul_const g))
  have hF0 (x : G) : 0 ≤ F x := mul_nonneg (weight_nonneg hPK x) (weight_nonneg hPK (x * g))
  have hcov (p : P) (x : G) : ENNReal.ofReal (F (p.val * x)) =
      (modularCharacter p : ℝ≥0∞) * ENNReal.ofReal (F x) := by
    have hmul (y : G) : w (p.val * y) = (NNReal.sqrt (modularCharacter p) : ℝ) * w y :=
      iwasawaWeight_mul_left (modularCharacter_units_eq_one hP) p y
    change ENNReal.ofReal (w (p.val * x) * w ((p.val * x) * g)) = _
    rw [mul_assoc, hmul, hmul]
    rw [show (↑(NNReal.sqrt (modularCharacter p)) * w x) *
        (↑(NNReal.sqrt (modularCharacter p)) * w (x * g)) =
        (↑(NNReal.sqrt (modularCharacter p)) : ℝ) ^ 2 * F x from by dsimp [F]; ring]
    rw [← NNReal.coe_pow, NNReal.sq_sqrt, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  have hbc : Continuous (fun x => (b x : ℝ)) := NNReal.continuous_coe.comp b.continuous
  have hbs : HasCompactSupport (fun x => (b x : ℝ)) :=
    HasCompactSupport.intro hb fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have hfi : Integrable (fun x => (b x : ℝ) * F x) μG :=
    (hbc.mul hF).integrable_of_hasCompactSupport hbs.mul_right
  have hmi : Integrable (fun x => (b x : ℝ) * w x ^ 2) μG :=
    (hbc.mul (hw.pow 2)).integrable_of_hasCompactSupport hbs.mul_right
  have hxi : Integrable (fun k : K => w (k.val * g)) ν :=
    (hw.comp (continuous_subtype_val.mul_const g)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfk (k : K) : F k.val = w (k.val * g) := by
    change w k.val * w (k.val * g) = _
    rw [show w k.val = 1 from iwasawaWeight_of_mem (modularCharacter_units_eq_one hP) k.property,
      one_mul]
  have h : (∫⁻ x, (b x : ℝ≥0∞) * ENNReal.ofReal (F x) ∂μG) =
      (∫⁻ x, (b x : ℝ≥0∞) * ENNReal.ofReal (w x ^ 2) ∂μG) *
        (∫⁻ k : K, ENNReal.ofReal (F k.val) ∂ν) :=
    lintegral_eq_mul_compactAverage_of_modularEquivariance (hPK := hPK)
      μG μP hP (ENNReal.continuous_ofReal.comp hF).measurable hcov hnorm
  have hl (x : G) : (b x : ℝ≥0∞) * ENNReal.ofReal (F x) =
      ENNReal.ofReal ((b x : ℝ) * F x) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hm (x : G) : (b x : ℝ≥0∞) * ENNReal.ofReal (w x ^ 2) =
      ENNReal.ofReal ((b x : ℝ) * w x ^ 2) := by
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hl0 (x : G) : 0 ≤ (b x : ℝ) * F x := mul_nonneg (NNReal.coe_nonneg _) (hF0 x)
  have hm0 (x : G) : 0 ≤ (b x : ℝ) * w x ^ 2 := mul_nonneg (NNReal.coe_nonneg _) (sq_nonneg _)
  have hxi0 (k : K) : 0 ≤ w (k.val * g) := weight_nonneg hPK _
  have hl' : (∫⁻ x, (b x : ℝ≥0∞) * ENNReal.ofReal (F x) ∂μG) =
      ENNReal.ofReal (∫ x, (b x : ℝ) * F x ∂μG) :=
    (lintegral_congr hl).trans (ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall hl0)).symm
  have hm' : (∫⁻ x, (b x : ℝ≥0∞) * ENNReal.ofReal (w x ^ 2) ∂μG) =
      ENNReal.ofReal (coinducedModularMass hPK μG b) :=
    (lintegral_congr hm).trans (ofReal_integral_eq_lintegral_ofReal hmi
      (Filter.Eventually.of_forall hm0)).symm
  have hx' : (∫⁻ k : K, ENNReal.ofReal (F k.val) ∂ν) = ENNReal.ofReal (Ξ g) :=
    (lintegral_congr fun k => congrArg ENNReal.ofReal (hfk k)).trans
      (ofReal_integral_eq_lintegral_ofReal hxi (Filter.Eventually.of_forall hxi0)).symm
  rw [hl', hm', hx'] at h
  have hmass0 : 0 ≤ coinducedModularMass hPK μG b := integral_nonneg hm0
  have hXi0 : 0 ≤ Ξ g := integral_nonneg hxi0
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg hl0),
    ENNReal.toReal_ofReal hmass0, ENNReal.toReal_ofReal hXi0]
    using congrArg ENNReal.toReal h

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : ContRepresentation ℂ P V)
  (hmod : ∀ (p : P) (v : V), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2)

local notation "Sections" => π.coindV (subgroupSubtypeHom P)
local notation "A" => π.coind (subgroupSubtypeHom P)
local notation "J" => coinducedHilbertEmbedding π b hb μG μP hnorm hmod
local notation "β" => coinducedHilbertAction π b hb μG μP hnorm hmod
local notation "B" => coinducedInvariantPositiveForm π b hb μG μP hnorm hmod

private def compactRestriction (f : Sections) : C(K, V) :=
  f.val.comp ⟨Subtype.val, continuous_subtype_val⟩

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] [MeasurableSpace P] [BorelSpace P] in
include hmod in
private theorem norm_section_le_iwasawaWeight (f : Sections) (x : G) :
    ‖f.val x‖ ≤ ‖compactRestriction (K := K) π f‖ * w x := by
  obtain ⟨k, hk, hx⟩ := exists_iwasawaFactor hPK x
  let p := iwasawaFactor hPK x
  have hcov : f.val x = π p (f.val k) := hx ▸ f.property p k
  have hs : ‖π p (f.val k)‖ = Real.sqrt (modularCharacter p : ℝ) * ‖f.val k‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (π p (f.val k))), hmod,
      Real.sqrt_mul (NNReal.coe_nonneg _), Real.sqrt_sq (norm_nonneg (f.val k))]
  have hf : ‖f.val k‖ ≤ ‖compactRestriction (K := K) π f‖ :=
    (compactRestriction π f).norm_coe_le_norm ⟨k, hk⟩
  rw [hcov, hs, mul_comm, show w x = Real.sqrt (modularCharacter p : ℝ) from Real.coe_sqrt]
  exact mul_le_mul_of_nonneg_right hf (Real.sqrt_nonneg _)

omit [LocallyCompactSpace P] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace P] [BorelSpace P] [μG.IsMulRightInvariant] in
private theorem coeFn_coinducedWeightedL2 (f : Sections) :
    coinducedWeightedL2 π b hb μG f =ᵐ[μG] fun x => Real.sqrt (b x : ℝ) • f.val x := by
  let F (x : G) := Real.sqrt (b x : ℝ) • f.val x
  have hF : Continuous F :=
    (Real.continuous_sqrt.comp (NNReal.continuous_coe.comp b.continuous)).smul f.val.continuous
  have hf : MemLp F 2 μG := hF.memLp_of_hasCompactSupport <|
    HasCompactSupport.intro hb fun x hx => by
      dsimp [F]
      simp [image_eq_zero_of_notMem_tsupport hx]
  have he : coinducedWeightedL2 π b hb μG f = hf.toLp F := rfl
  rw [he]
  exact hf.coeFn_toLp

include hP in
/-- All coefficients of continuous sections in the invariant Hilbert
completion are bounded by a constant times the scalar spherical function. -/
theorem norm_coinducedHilbertCoefficient_le_xi (f e : Sections) (g : G) :
    ‖⟪J f, β g (J e)⟫_ℂ‖ ≤
      (‖compactRestriction (K := K) π f‖ * ‖compactRestriction (K := K) π e‖ *
        coinducedModularMass hPK μG b) * Ξ g := by
  rw [coinducedHilbertAction_embedding]
  change ‖⟪(B).toHilbert f, (B).toHilbert (A g e)⟫_ℂ‖ ≤ _
  rw [InvariantPositiveForm.inner_toHilbert]
  change ‖⟪coinducedWeightedL2 π b hb μG f, coinducedWeightedL2 π b hb μG (A g e)⟫_ℂ‖ ≤ _
  rw [L2.inner_def]
  let M := ‖compactRestriction (K := K) π f‖ * ‖compactRestriction (K := K) π e‖
  let F (x : G) := (b x : ℝ) * (w x * w (x * g))
  have hw : Continuous w :=
    continuous_modularIwasawaWeight hP (isCompact_iff_compactSpace.mpr inferInstance)
  have hbs : HasCompactSupport (fun x => (b x : ℝ)) :=
    HasCompactSupport.intro hb fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have hF : Integrable F μG :=
    ((NNReal.continuous_coe.comp b.continuous).mul
      (hw.mul (hw.comp (continuous_id.mul_const g)))).integrable_of_hasCompactSupport hbs.mul_right
  have hbound : ∀ᵐ x ∂μG,
      ‖⟪(coinducedWeightedL2 π b hb μG f) x, (coinducedWeightedL2 π b hb μG (A g e)) x⟫_ℂ‖
        ≤ M * F x := by
    filter_upwards [coeFn_coinducedWeightedL2 μG b hb π f,
      coeFn_coinducedWeightedL2 μG b hb π (A g e)] with x hx hy
    rw [hx, hy]
    change ‖⟪Real.sqrt (b x : ℝ) • f.val x, Real.sqrt (b x : ℝ) • e.val (x * g)⟫_ℂ‖ ≤ _
    refine (norm_inner_le_norm _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [show (Real.sqrt (b x : ℝ) * ‖f.val x‖) *
      (Real.sqrt (b x : ℝ) * ‖e.val (x * g)‖) =
      (Real.sqrt (b x : ℝ)) ^ 2 * (‖f.val x‖ * ‖e.val (x * g)‖) by ring,
      Real.sq_sqrt (NNReal.coe_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul
      (norm_section_le_iwasawaWeight hPK π hmod f x)
      (norm_section_le_iwasawaWeight hPK π hmod e (x * g)) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (weight_nonneg hPK x))) (NNReal.coe_nonneg _)).trans_eq ?_
    dsimp [M, F]
    ring
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hF.const_mul M) hbound).trans_eq ?_)
  rw [integral_const_mul, show (∫ x, F x ∂μG) = coinducedModularMass hPK μG b * Ξ g from
    integral_modularIwasawaWeight_mul hPK hP μG μP b hb hnorm g]
  exact (mul_assoc _ _ _).symm

include hP in
/-- An `Lᵖ` bound for the scalar spherical function transfers to all
coefficients of the continuous-section image. -/
theorem memLp_coinducedHilbertCoefficient {p : ℝ≥0∞}
    (hxi : MemLp Ξ p μG) (f e : Sections) :
    MemLp (fun g : G => ⟪J f, β g (J e)⟫_ℂ) p μG := by
  have hβ := isContinuousRepresentation_coinducedHilbertAction π b hb μG μP hnorm hmod
  have hcont : Continuous (fun g : G => ⟪J f, β g (J e)⟫_ℂ) :=
    continuous_const.inner (continuous_orbit hβ (J e))
  exact (hxi.const_mul _).mono' hcont.aestronglyMeasurable <|
    Filter.Eventually.of_forall (norm_coinducedHilbertCoefficient_le_xi hPK hP μG μP
      b hb hnorm π hmod f e)

end Langlands.Archimedean
