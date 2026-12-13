import Langlands.Representation.Shahidi.RectangularExchangeDeterminantBound
import Langlands.Representation.RankinSelberg.WhittakerRowSliceCompactSupportProof

/-! # Compact pivot support in the rectangular exchange -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis MeasureTheory RankinSelberg Whittaker
open scoped NNReal

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier := (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel F.Carrier
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩
private local instance glTopologicalGroup (k : ℕ) :
    IsTopologicalGroup (GeneralLinear k F.Carrier) := (T).generalLinearTopologicalGroup k
private local instance glLocallyCompact (k : ℕ) :
    LocallyCompactSpace (GeneralLinear k F.Carrier) := (T).generalLinearLocallyCompactSpace k
private local instance glSecondCountable (k : ℕ) :
    SecondCountableTopology (GeneralLinear k F.Carrier) := (T).generalLinearSecondCountableTopology k
private local instance glMeasurable (k : ℕ) : MeasurableSpace (GeneralLinear k F.Carrier) := borel _
private local instance glBorel (k : ℕ) : BorelSpace (GeneralLinear k F.Carrier) := ⟨rfl⟩

variable (m : ℕ)

local notation "r" => (m + 1)
local notation "G" => GeneralLinear (m + 1) F.Carrier

/-- The determinant norm and inverse determinant norm are simultaneously
bounded on this set. -/
def rectangularPivotDeterminantBand (B : ℝ) : Set G :=
  {g | (((T).determinantNorm r g : ℝ≥0) : ℝ) ≤ B ∧
    (((T).determinantNorm r g⁻¹ : ℝ≥0) : ℝ) ≤ B}

private theorem scalarNorm_inv (z : F.Carrierˣ) :
    (T).normalizedAbs ((z⁻¹ : F.Carrierˣ) : F.Carrier) = ((T).normalizedAbs (z : F.Carrier))⁻¹ := by
  rw [← (T).normalizedAbsUnits_coe, ← (T).normalizedAbsUnits_coe, map_inv, Units.val_inv_eq_inv_val,
    NNReal.coe_inv]

/-- A compact scalar cover becomes compact on bounded determinant bands.
Inverting the matrices in the cover gives the same conclusion. -/
theorem exists_compact_inverseScalarSaturation_detBand (K : Set G) (hK : IsCompact K)
    {B : ℝ} (hB : 0 < B) :
    ∃ Q : Set G, IsCompact Q ∧ ∀ g ∈ rectangularPivotDeterminantBand F m B,
      g⁻¹ ∈ scalarSaturation K → g ∈ Q := by
  let N (g : G) : ℝ := ((T).determinantNorm r g : ℝ≥0)
  have hN : Continuous N := NNReal.continuous_coe.comp
    (Units.continuous_val.comp ((T).determinantNormContinuous r).continuous)
  obtain ⟨M₁, hM₁⟩ := hK.bddAbove_image hN.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.bddAbove_image (hN.comp continuous_inv).continuousOn
  let M := max 1 (max M₁ M₂)
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let R := max 1 (B * M)
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let A : Set F.Carrierˣ := {z | R⁻¹ ≤ (T).normalizedAbs (z : F.Carrier) ∧
    (T).normalizedAbs (z : F.Carrier) ≤ R}
  have hA : IsCompact A := isCompact_normalizedAbs_annulus_units T (inv_pos.mpr hRp)
  let f (z : F.Carrierˣ × G) := (scalar z.1 * z.2)⁻¹
  have hf : Continuous f := (((GeneralLinear.scalarContinuous («n» := r)).continuous.comp
    continuous_fst).mul continuous_snd).inv
  refine ⟨f '' (A ×ˢ K), (hA.prod hK).image hf, ?_⟩
  intro g hg hgK
  obtain ⟨z, k, hk, he⟩ := hgK
  have hK₁ : N k ≤ M := (hM₁ ⟨k, hk, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hK₂ : N k⁻¹ ≤ M := (hM₂ ⟨k, hk, rfl⟩).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNN (g : G) : 0 ≤ N g := NNReal.coe_nonneg _
  have hdet (z : F.Carrierˣ) (k : G) :
      N (scalar z * k) = (T).normalizedAbs z ^ r * N k := by
    simp only [N, map_mul, (T).determinantNorm_scalar r, Units.val_mul, Units.val_pow_eq_pow_val,
      NNReal.coe_mul, NNReal.coe_pow, (T).normalizedAbsUnits_coe]
  have hcancel (k : G) : N k * N k⁻¹ = 1 := by
    change (((T).determinantNorm r k : ℝ≥0) : ℝ) * (((T).determinantNorm r k⁻¹ : ℝ≥0) : ℝ) = 1
    rw [← NNReal.coe_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, NNReal.coe_one]
  have he' : g = scalar z⁻¹ * k⁻¹ := by
    have H := congrArg Inv.inv he
    rw [inv_inv, mul_inv_rev, ← map_inv scalar, ← Matrix.GeneralLinearGroup.scalar_commute] at H
    exact H
  have hup : (T).normalizedAbs (z : F.Carrier) ^ r ≤ B * M := by
    calc
      _ = N g⁻¹ * N k⁻¹ := by rw [he, hdet, mul_assoc, hcancel, mul_one]
      _ ≤ B * M := mul_le_mul hg.2 hK₂ (hNN _) hB.le
  have hdn : (T).normalizedAbs ((z⁻¹ : F.Carrierˣ) : F.Carrier) ^ r ≤ B * M := by
    calc
      _ = N g * N k := by
        rw [he', hdet, mul_assoc, show N k⁻¹ * N k = 1 from (mul_comm _ _).trans (hcancel k), mul_one]
      _ ≤ B * M := mul_le_mul hg.1 hK₁ (hNN _) hB.le
  have hbound (x : ℝ) (hx : 0 ≤ x) (hpow : x ^ r ≤ B * M) : x ≤ R := by
    by_cases h : x ≤ 1
    · exact h.trans (le_max_left _ _)
    · have h' : x ≤ x ^ r := by
        rw [pow_succ]
        simpa using mul_le_mul_of_nonneg_right (one_le_pow₀ (le_of_not_ge h) (n := m)) hx
      exact h'.trans (hpow.trans (le_max_right _ _))
  have hupper := hbound _ ((T).normalizedAbs_nonneg _) hup
  have hlower := hbound _ ((T).normalizedAbs_nonneg _) hdn
  rw [scalarNorm_inv F] at hlower
  have hzp : 0 < (T).normalizedAbs (z : F.Carrier) := by
    rw [← (T).normalizedAbsUnits_coe]
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ((T).normalizedAbsUnits z).ne_zero)
  have haz : z ∈ A := ⟨(inv_le_comm₀ hzp hRp).mp hlower, hupper⟩
  exact ⟨(z, k), ⟨haz, hk⟩, by change (scalar z * k)⁻¹ = g; rw [← he, inv_inv]⟩

variable (d : ℕ)
local notation "n" => (d + 1 + m)
local notation "Gb" => GeneralLinear (d + 1 + (m + 1)) F.Carrier
local notation "XMat" => Matrix (Fin (m + 1)) (Fin (d + 1)) F.Carrier

/-- Uniform compact pivot support on a compact target rectangle, using a
smooth dual in the supercuspidal first block and a Whittaker coefficient
with compact unipotent and scalar cover in the second block. -/
theorem exists_rectangularExchange_compactPivot
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (hπ : IsSmooth π) (hcusp : GeneralLinear.IsSupercuspidal π) (hirr : π.IsIrreducible)
    (L : SmoothDual π) (v : V) (W : Gb → ℂ) (hW : HasWhittakerCompactScalarCover F n W)
    (C : Set XMat) (hC : IsCompact C) :
    ∃ Q : Set G, IsCompact Q ∧ ∀ (X : XMat) (g : G), X ∈ C →
      L.val (π g⁻¹ v) ≠ 0 → W (rectangularExchangeSecondArgument F m d g X) ≠ 0 → g ∈ Q := by
  let a := biSmoothCoefficient π L (⟨v, hπ v⟩ : smoothVectors π)
  have ha : a ∈ biSmoothMatrixCoefficients π := Submodule.subset_span ⟨L, ⟨v, hπ v⟩, rfl⟩
  obtain ⟨_, _, hs⟩ := exists_centralCharacter_compactScalarSupport T π hcusp hirr
  obtain ⟨_, _, K, hK, hKS⟩ := hs ⟨a, ha⟩
  obtain ⟨B, hB, hbound⟩ := rectangularExchange_determinantNorm_bounds F m d W hW C hC
  obtain ⟨Q, hQ, hsub⟩ := exists_compact_inverseScalarSaturation_detBand F m K hK hB
  exact ⟨Q, hQ, fun X g hX hg h => hsub g (hbound X g hX h) (hKS hg)⟩

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (d + 1 + (m + 1)) F.Carrier) V₂)

/-- The pivot kernel is absolutely integrable at every spectral parameter
when its first smooth-dual coefficient and the second Whittaker coefficient
have the indicated compact covers. -/
theorem rectangularExchange_integrableMellinKernel
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    (hcusp : GeneralLinear.IsSupercuspidal π₁) (hirr : π₁.IsIrreducible)
    (L : SmoothDual π₁) (ℓ : V₂ →ₗ[ℂ] ℂ) (v₁ : V₁) (v₂ : V₂)
    (hW : HasWhittakerCompactScalarCover F n (fun g => ℓ (π₂ g v₂)))
    (ν : AdditiveHaarMeasure F.Carrier) (s : ℂ) (X : XMat) :
    Integrable (fun g => rectangularExchangeMellinKernel F m d π₁ π₂ L.val ℓ v₁ v₂ s g X)
      (rectangularExchangePivotHaar F m ν) := by
  let : IsFiniteMeasureOnCompacts (rectangularExchangePivotHaar F m ν) := by
    rw [rectangularExchangePivotHaar_eq_smul]
    infer_instance
  obtain ⟨Q, hQ, hcov⟩ := exists_rectangularExchange_compactPivot F m d π₁ hπ₁ hcusp hirr
    L v₁ _ hW {X} isCompact_singleton
  have hX : Continuous (fun g : G => (g, X)) := continuous_id.prodMk continuous_const
  have hct := (continuous_rectangularExchangeMellinKernel F m d π₁ π₂ L.val ℓ v₁ v₂ hπ₁ hπ₂ s).comp hX
  apply hct.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro hQ
  intro g hg
  by_contra hn
  unfold rectangularExchangeMellinKernel at hn
  have hn' := mul_ne_zero_iff.mp hn
  exact hg (hcov X g (Set.mem_singleton _) (mul_ne_zero_iff.mp hn'.1).2 hn'.2)

end Langlands.Shahidi
