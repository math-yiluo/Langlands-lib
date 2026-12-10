import Langlands.Representation.RealReductive.UnitaryLieFactorTraceDensity

/-!
# Trace-normalized Haar measure in product boost coordinates

The compact factors have trace scale one. Each complex rectangular entry
contributes a factor of two to the trace-normalized measure, relative to
Lebesgue measure in its real and imaginary coordinates.
-/

open Langlands.LinearLieGroup Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Matrix.Norms.L2Operator NNReal

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

local notation "U" k:max s:max => signatureUnitary k s
local notation "K" k:max => unitaryGroup (Fin k) ℂ
local notation "V" k:max s:max =>
  skewCommutant (signatureAdjoint k s) (1 : Matrix (Fin k) (Fin k) ℂ)
local notation "B" k:max s:max => LinearMap.BilinForm.restrict (matrixRealTraceForm k) (V k s)
local notation "expModel" k:max s:max => isExpLieAlgebra_signatureUnitary k s

private local instance (k s : ℕ) : MeasurableSpace (U k s) := borel _
private local instance (k s : ℕ) : BorelSpace (U k s) := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (K k) := borel _
private local instance (k : ℕ) : BorelSpace (K k) := ⟨rfl⟩
private local instance (k : ℕ) : SecondCountableTopology (K k) :=
  TopologicalSpace.Subtype.secondCountableTopology _
private local instance (k : ℕ) : CompactSpace (K k) :=
  isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup

private theorem exists_definiteSignatureTraceHaar (k : ℕ) :
    ∃ μ : Measure (U k k), μ.IsHaarMeasure ∧
      (expModel k k).HasExponentialDensity μ (B k k) 1 :=
  (expModel k k).exists_normalizedExponentialHaar (B k k)
    (nondegenerate_matrixRealTraceForm_signature k k)

/-- Haar measure of exponential density one for the definite signature Lie algebra. -/
def definiteSignatureTraceHaar (k : ℕ) : Measure (U k k) :=
  (exists_definiteSignatureTraceHaar k).choose

instance isHaarMeasure_definiteSignatureTraceHaar (k : ℕ) :
    IsHaarMeasure (definiteSignatureTraceHaar k) :=
  (exists_definiteSignatureTraceHaar k).choose_spec.1

theorem hasExponentialDensity_definiteSignatureTraceHaar (k : ℕ) :
    (expModel k k).HasExponentialDensity (definiteSignatureTraceHaar k) (B k k) 1 :=
  (exists_definiteSignatureTraceHaar k).choose_spec.2

/-- Trace-normalized Haar on the compact matrix unitary group. -/
def unitaryCompactTraceHaar (k : ℕ) : Measure (K k) :=
  (definiteSignatureTraceHaar k).map (definiteSignatureUnitaryEquiv k)

instance isHaarMeasure_unitaryCompactTraceHaar (k : ℕ) :
    IsHaarMeasure (unitaryCompactTraceHaar k) :=
  (definiteSignatureUnitaryEquiv k).isHaarMeasure_map _

variable {ι : Type*} (n : ℕ) (p : ι → ℕ)

local notation "PosRank" i:max => min n (p i)
local notation "NegRank" i:max => n - min n (p i)
local notation "Pairs" i:max => Fin (PosRank i) × Fin (NegRank i)
local notation "G" => productUnitaryGroup ι n p
local notation "L" => unitaryLie ι n p
local notation "hG" => isExpLieAlgebra_unitaryLie ι n p
local notation "BG" => unitaryTraceForm ι n p

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra
  productMatrices_completeSpace

/-- The product of the two trace-normalized compact measures in a boost factor. -/
def unitaryLieCompactTraceHaar (i : ι) : Measure (K (PosRank i) × K (NegRank i)) :=
  (unitaryCompactTraceHaar (PosRank i)).prod (unitaryCompactTraceHaar (NegRank i))

instance isHaarMeasure_unitaryLieCompactTraceHaar (i : ι) :
    IsHaarMeasure (unitaryLieCompactTraceHaar n p i) :=
  inferInstanceAs (IsHaarMeasure ((unitaryCompactTraceHaar (PosRank i)).prod
    (unitaryCompactTraceHaar (NegRank i))))

instance isFiniteMeasure_unitaryLieCompactTraceHaar (i : ι) :
    IsFiniteMeasure (unitaryLieCompactTraceHaar n p i) := inferInstance

variable [Fintype ι]

/-- The number of complex rectangular entries in the product boost. -/
def unitaryLieBoostCrossCard : ℕ :=
  Fintype.card (Σ i, Pairs i)

theorem unitaryLieBoostCrossCard_eq_sum :
    unitaryLieBoostCrossCard n p = ∑ i, PosRank i * NegRank i := by
  simp [unitaryLieBoostCrossCard, Fintype.card_sigma]

private theorem hasTraceDensity_unitaryLieBoostHaar_compactTrace :
    HasTraceDensity ι n (unitaryLieBoostHaar p (unitaryLieCompactTraceHaar n p))
      (unitaryMatrices ι n p) L (((2 : ℝ) ^ unitaryLieBoostCrossCard n p)⁻¹) := by
  classical
  let η := unitaryLieCompactTraceHaar n p
  let μ (i : ι) : Measure (U n (p i)) :=
    signatureBoostStandardHaarMeasure signatureBoostCrossMeasure (η i)
  let (i : ι) : IsHaarMeasure (μ i) := isHaarMeasure_signatureBoostStandardHaarMeasure _ _
  have hμ (i : ι) : (expModel n (p i)).HasExponentialDensity (μ i) (B n (p i))
      (((2 : ℝ) ^ (PosRank i * NegRank i))⁻¹) :=
    hasExponentialDensity_signatureBoostStandardHaarMeasure
      (definiteSignatureTraceHaar (PosRank i)) (definiteSignatureTraceHaar (NegRank i))
      (hasExponentialDensity_definiteSignatureTraceHaar (PosRank i))
      (hasExponentialDensity_definiteSignatureTraceHaar (NegRank i))
  rw [unitaryLieBoostHaar_eq_factorProductMeasure, unitaryLieBoostCrossCard_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_inv_distrib]
  exact hasTraceDensity_unitaryLieFactorProductMeasure p μ _ hμ

/-- The product boost measure with trace scale one. -/
def unitaryLieBoostTraceHaar : Measure G :=
  (2 : ℝ≥0) ^ unitaryLieBoostCrossCard n p •
    unitaryLieBoostHaar p (unitaryLieCompactTraceHaar n p)

instance isHaarMeasure_unitaryLieBoostTraceHaar :
    IsHaarMeasure (unitaryLieBoostTraceHaar n p) := by
  unfold unitaryLieBoostTraceHaar
  let : IsHaarMeasure (unitaryLieBoostHaar p (unitaryLieCompactTraceHaar n p)) :=
    isHaarMeasure_unitaryLieBoostHaar p _
  exact IsHaarMeasure.nnreal_smul (μ := _) (by positivity)

theorem hasTraceDensity_unitaryLieBoostTraceHaar :
    HasTraceDensity ι n (unitaryLieBoostTraceHaar n p) (unitaryMatrices ι n p) L 1 := by
  let a : ℝ≥0 := (2 : ℝ≥0) ^ unitaryLieBoostCrossCard n p
  have hμ := (hasTraceDensity_unitaryLie_iff p _ _).mp
    (hasTraceDensity_unitaryLieBoostHaar_compactTrace n p)
  apply (hasTraceDensity_unitaryLie_iff p _ _).mpr
  have ha : (a : ℝ) * (((2 : ℝ) ^ unitaryLieBoostCrossCard n p)⁻¹) = 1 := by
    exact mul_inv_cancel₀ (by positivity)
  exact ha ▸ hμ.nnreal_smul a

/-- The trace scale determines the multiple of the normalized boost measure. -/
theorem eq_smul_unitaryLieBoostTraceHaar (μ : Measure G) [μ.IsHaarMeasure]
    {c : ℝ} (hc : 0 < c)
    (hμ : HasTraceDensity ι n μ (unitaryMatrices ι n p) L c) :
    μ = c.toNNReal • unitaryLieBoostTraceHaar n p := by
  let a := c.toNNReal
  have ha : (a : ℝ) = c := Real.coe_toNNReal _ hc.le
  have ha0 : a ≠ 0 := by
    intro h
    exact hc.ne' (ha.symm.trans (by simp [h]))
  let : IsHaarMeasure (a • unitaryLieBoostTraceHaar n p) :=
    IsHaarMeasure.nnreal_smul (μ := _) ha0
  have hν := (hasTraceDensity_unitaryLie_iff p _ _).mp
    (hasTraceDensity_unitaryLieBoostTraceHaar n p)
  exact (hG).eq_of_hasExponentialDensity (unitaryTraceForm_nondegenerate ι n p) hc
    (by simpa only [ha, mul_one] using hν.nnreal_smul a)
    ((hasTraceDensity_unitaryLie_iff p _ _).mp hμ)

end

end Langlands.RealReductive
