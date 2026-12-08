import Langlands.Representation.Shahidi.LocalCoefficientGammaStatement
import Langlands.Representation.Shahidi.EqualRankCoordinateNormalization
import Langlands.Representation.Shahidi.EqualRankCompactNormalization
import Langlands.Representation.Shahidi.EqualRankHaarTransport
import Langlands.Representation.Shahidi.EqualRankIwasawaNormalization
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonGLAdditive
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonSingularNull
import Langlands.Representation.RankinSelberg.TwoBlockDominantEqualDuality
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity
import Langlands.Representation.RankinSelberg.UnipotentUnimodularity
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.UnitsHaarCoordinates

/-! # Equal-rank geometric measure normalization

The geometric equations of Shahidi (1984), pp. 75–77, admit measures with a
prescribed rectangular intertwining measure and a prescribed common rectangular
Jacquet measure. The choices use only the field, character, rank and measures. -/

noncomputable section

open MeasureTheory Measure
open scoped NNReal ENNReal Topology

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis QuotientIntegration RankinSelberg
open RankinSelberg.RecursiveIntegration RankinSelberg.GLDeterminantDensity

universe uF

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T[" F "]" => PadicField.canonicalTopologicalData F
local notation "𝒪[" F "]" => PadicField.TopologicalData.Integers T[F]
local notation "𝒦[" F ", " n "]" => GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]

local instance : TopologicalSpace F.Carrier := T[F].topology
local instance : ValuativeRel F.Carrier := T[F].valuativeRel
local instance : IsNonarchimedeanLocalField F.Carrier := T[F].localField
local instance : T2Space F.Carrier := T[F].fieldT2
local instance : SecondCountableTopology F.Carrier := T[F].secondCountableTopology
local instance : SigmaCompactSpace F.Carrier := T[F].sigmaCompactSpace
local instance : TotallyDisconnectedSpace F.Carrier := by
  let : NonarchimedeanRing F.Carrier := by
    convert! ValuativeRel.nonarchimedeanRing F.Carrier
    exact Valuation.toTopologicalSpace_eq _
  infer_instance
local instance : MeasurableSpace F.Carrier := borel _
local instance : BorelSpace F.Carrier := ⟨rfl⟩
local instance : LocallyCompactSpace F.Carrierˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := F.Carrier)).locallyCompactSpace
local instance : SecondCountableTopology F.Carrierˣ :=
  Units.isEmbedding_val₀.secondCountableTopology
local instance : MeasurableSpace F.Carrierˣ := borel _
local instance : BorelSpace F.Carrierˣ := ⟨rfl⟩
local instance (n : ℕ) : LocallyCompactSpace (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F.Carrier))
local instance (n : ℕ) : SecondCountableTopology (Matrix (Fin n) (Fin n) F.Carrier) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F.Carrier))
local instance (n : ℕ) : SecondCountableTopology (GeneralLinear n F.Carrier) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F.Carrier) n).isEmbedding.secondCountableTopology
local instance (n : ℕ) : MeasurableSpace (GeneralLinear n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (GeneralLinear n F.Carrier) := ⟨rfl⟩
local instance (n : ℕ) : SecondCountableTopology (upperUnipotent n F.Carrier) :=
  Topology.IsEmbedding.subtypeVal.secondCountableTopology
local instance (n : ℕ) : MeasurableSpace (upperUnipotent n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (upperUnipotent n F.Carrier) := ⟨rfl⟩
local instance (n : ℕ) : MeasurableSpace (KirillovQuotient n F.Carrier) := borel _
local instance (n : ℕ) : BorelSpace (KirillovQuotient n F.Carrier) := ⟨rfl⟩
local instance (n : ℕ) : MeasurableSpace 𝒦[F, n] := borel _
local instance (n : ℕ) : BorelSpace 𝒦[F, n] := ⟨rfl⟩
local instance (n : ℕ) : CompactSpace 𝒦[F, n] :=
  isCompact_iff_compactSpace.mp (GeneralLinearGroup.isCompact_integralSubgroup _ _
    (HarmonicAnalysis.GeneralLocalField.isCompact_integer F.Carrier))
local instance : (𝓝[≠] (0 : F.Carrier)).NeBot :=
  @NormedField.nhdsNE_neBot F.Carrier F.canonicalNormedField 0

private theorem integralSubgroup_eq_conductor (r : ℕ) :
    𝒦[F, r + 1] = Conductor.integralSubgroup 𝒪[F] r := by
  ext g
  simp only [GeneralLinearGroup.mem_integralSubgroup, Conductor.mem_integralSubgroup]

private theorem normalizedHaar_map_eq_restrict {G : Type uF} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (K : Subgroup G) [m : MeasurableSpace K] [BorelSpace K] [CompactSpace K]
    (hK : IsOpen (K : Set G)) (μ : Measure G) [μ.IsHaarMeasure] (h1 : μ (K : Set G) = 1) :
    (HarishChandraSchwartz.normalizedHaar K).map Subtype.val = μ.restrict K := by
  have hSub : @BorelSpace K _ Subtype.instMeasurableSpace := inferInstance
  have hm : m = Subtype.instMeasurableSpace :=
    BorelSpace.measurable_eq.trans hSub.measurable_eq.symm
  subst m
  have h := Analysis.restrict_eq_smul_map_normalizedHaar μ K
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)) hK
  simpa only [h1, one_smul] using h.symm

private theorem normalizedHaar_map_compact (r : ℕ) :
    (HarishChandraSchwartz.normalizedHaar 𝒦[F, r + 1]).map Subtype.val =
      (generalLinearHaar F.Carrier r).restrict (𝒦[F, r + 1] : Set _) := by
  have hK : IsOpen (𝒦[F, r + 1] : Set (GeneralLinear (r + 1) F.Carrier)) :=
    GeneralLinearGroup.isOpen_integralSubgroup _ _
      (HarmonicAnalysis.GeneralLocalField.isOpen_integer F.Carrier)
  have h1 : generalLinearHaar F.Carrier r (𝒦[F, r + 1] : Set _) = 1 := by
    rw [integralSubgroup_eq_conductor, generalLinearHaar_integralSubgroup]
  exact normalizedHaar_map_eq_restrict 𝒦[F, r + 1] hK (generalLinearHaar F.Carrier r) h1

private theorem columnHaar_map_det (r : ℕ)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) F.Carrier) (hM : M.det ≠ 0) :
    (columnHaar F.Carrier r).map (Matrix.toLin' M) =
      (T[F].normalizedAbsHom M.det)⁻¹ • columnHaar F.Carrier r :=
  haarMeasure_map_matrix (Measure.addHaar : Measure F.Carrier) T[F].normalizedAbsHom
    (fun a ha => padicScalarHaarScaling F T[F] Measure.addHaar (Units.mk0 a ha)) (columnHaar F.Carrier r) hM

private theorem centralCompactNormalized_inv (r : ℕ) {c : ℝ≥0} (hc : 0 < c) :
    IsCentralCompactNormalized 𝒪[F] (r + 1) (generalLinearHaar F.Carrier r)
      (c⁻¹ • columnHaar F.Carrier r) (c • localMultiplicativeHaar F.Carrier) := by
  rw [isCentralCompactNormalized_iff, integralSubgroup_eq_conductor, generalLinearHaar_integralSubgroup,
    Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply, localMultiplicativeHaar_integerUnits]
  have hBox : columnHaar F.Carrier r (Set.univ.pi (fun _ => (𝒪[F] : Set F.Carrier))) = 1 :=
    columnHaar_integers r
  rw [hBox, mul_one, mul_one, one_mul, ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one]

private theorem iwasawaMeasureFromFactors_scale (r : ℕ) {c e : ℝ≥0} (hc : 0 < c) :
    iwasawaMeasureFromFactors 𝒪[F] (r + 1) T[F].shahidiAbsoluteValue
        (c⁻¹ • columnHaar F.Carrier r) (generalLinearHaar F.Carrier r)
        (c • localMultiplicativeHaar F.Carrier)
        (e • HarishChandraSchwartz.normalizedHaar 𝒦[F, r + 2]) =
      e • generalLinearHaar F.Carrier (r + 1) := by
  have h₀ := generalLinearHaar_eq_iwasawaMeasureFromFactors T[F].normalizedAbsHom
    T[F].shahidiAbsoluteValue (fun _ => rfl)
    (NNReal.continuous_coe.comp T[F].continuous_normalizedAbsHom) (columnHaar_map_det F r)
    (HarishChandraSchwartz.normalizedHaar 𝒦[F, r + 2]) (normalizedHaar_map_compact F (r + 1))
  rw [h₀]
  unfold iwasawaMeasureFromFactors iwasawaCoordinateMeasure
  rw [Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.prod_smul_right (μ := (columnHaar F.Carrier r).prod (generalLinearHaar F.Carrier r))
      (ν := localMultiplicativeHaar F.Carrier) c,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul, Measure.prod_smul_right,
    ← Measure.coe_nnreal_smul, withDensity_smul_measure, Measure.map_smul,
    Measure.coe_nnreal_smul]
  exact (continuous_iwasawaMeasureMap _ _).measurable.aemeasurable

private theorem unipotentProductMeasure_smul_column (r : ℕ) (c : ℝ≥0) :
    unipotentProductMeasure (unipotentHaar F.Carrier r) (c • columnHaar F.Carrier r) =
      c • unipotentHaar F.Carrier (r + 1) := by
  rw [unipotentHaar_eq_unipotentProductMeasure T[F].normalizedAbsHom (columnHaar_map_det F r)]
  unfold unipotentProductMeasure
  rw [Measure.prod_smul_right, ← Measure.coe_nnreal_smul, Measure.map_smul,
    Measure.coe_nnreal_smul]
  exact continuous_unipotentProduct.measurable.aemeasurable

set_option maxHeartbeats 1500000 in
/-- The geometric normalization can realize the rectangular intertwining and
Jacquet measures chosen before the representations. -/
theorem exists_equalRankGeometricNormalized (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : AdditiveHaarMeasure F.Carrier) (hν : IsSelfDual ψ ν)
    (νI νJ : AdditiveHaarMeasure F.Carrier) (r : ℕ) :
    ∃ d : EqualRankMeasureData 𝒪[F] (r + 1),
      IsEqualRankGeometricNormalized ψ T[F].shahidiAbsoluteValue d ∧
      d.intertwining = rectangularMeasure νI (r + 2) (r + 2) ∧
      d.jacquet = rectangularMeasure νJ (r + 2) (r + 2) ∧
      d.swappedJacquet = rectangularMeasure νJ (r + 2) (r + 2) := by
  let e := rectangularHaarScalar F νI (r + 1)
  have he : 0 < e := rectangularHaarScalar_pos F νI (r + 1)
  let dg := e • generalLinearHaar F.Carrier (r + 1)
  let dk := e • HarishChandraSchwartz.normalizedHaar 𝒦[F, r + 2]
  let : dg.IsHaarMeasure := IsHaarMeasure.nnreal_smul _ he.ne'
  let : dk.IsHaarMeasure := IsHaarMeasure.nnreal_smul _ he.ne'
  let μI := rectangularMeasure νI (r + 2) (r + 2)
  let μJ := rectangularMeasure νJ (r + 2) (r + 2)
  let μ := rectangularMeasure ν (r + 2) (r + 2)
  let b := addHaarScalarFactor μI μ
  have hb : 0 < b := addHaarScalarFactor_pos_of_isAddHaarMeasure μI μ
  have hbI : μI = b • μ := isAddLeftInvariant_eq_smul μI μ
  let I := IsLocalRing.maximalIdeal 𝒪[F] ^ 1
  let S := idealFieldSet 𝒪[F] I
  let B := compactNormalizationTest 𝒪[F] (r + 1) I
  obtain ⟨hν₀, hν₁⟩ := idealFieldSet_maximalIdeal_pow_measure_pos_lt_top ν.measure 1
  obtain ⟨hdk₀, hdk₁⟩ := compactNormalizationTest_measure_pos_lt_top (r + 1) 1 dk
  let c : ℝ≥0 := (dk B).toNNReal / (ν.measure S).toNNReal ^ (r + 1)
  have hc : 0 < c := div_pos (ENNReal.toNNReal_pos hdk₀.ne' hdk₁.ne)
    (pow_pos (ENNReal.toNNReal_pos hν₀.ne' hν₁.ne) _)
  obtain ⟨dx, da, hx₀, hx, hxTail, ha, hCol⟩ := exists_equalRankCoordinateFactors (r := r) ν hc hb
  have hμA : matrixCoordinateMeasure da = μI := ha.trans hbI.symm
  let dz₀ := unitsMeasureFromField T[F].normalizedAbsHom ν.measure
  let : dz₀.IsHaarMeasure := unitsMeasureFromField_isHaar _ T[F].continuous_normalizedAbsHom _
    (fun z => padicScalarHaarScaling F T[F] ν.measure z)
  let zScale := c⁻¹ * haarScalarFactor dz₀ (localMultiplicativeHaar F.Carrier)
  have hzScale : 0 < zScale := mul_pos (inv_pos.mpr hc)
    (haarScalarFactor_pos_of_isHaarMeasure dz₀ (localMultiplicativeHaar F.Carrier))
  let dz := zScale • localMultiplicativeHaar F.Carrier
  let dnColumn := zScale⁻¹ • columnHaar F.Carrier r
  let dn := zScale⁻¹ • unipotentHaar F.Carrier (r + 1)
  let dnSmall := unipotentHaar F.Carrier r
  let dgSmall := generalLinearHaar F.Carrier r
  let : dz.IsHaarMeasure := IsHaarMeasure.nnreal_smul _ hzScale.ne'
  let : dnColumn.IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul _ (inv_ne_zero hzScale.ne')
  let : dn.IsHaarMeasure := IsHaarMeasure.nnreal_smul _ (inv_ne_zero hzScale.ne')
  obtain ⟨quot, hquot⟩ := compatibleMeasureExists (upperUnipotent (r + 1) F.Carrier)
    GeneralLinear.UpperUnipotent.isClosed dgSmall dnSmall
  let d : EqualRankMeasureData 𝒪[F] (r + 1) :=
    { dn₁ := dnSmall
      dn₂ := dnColumn
      dn := dn
      quotient := quot
      primedQuotient := reflectedQuotientMeasure (r + 1) F.Carrier quot
      daStar := dgSmall
      dzStar := dz
      dk := dk
      dgStar := dg
      dx := dx
      da := da
      intertwining := μI
      jacquet := μJ
      swappedJacquet := μJ
      upper := upperRadicalMeasure (r + 2) (r + 2) μI
      lower := lowerRadicalMeasure (r + 2) (r + 2) μJ }
  refine ⟨d, ?_, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, inferInstance,
      ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
      ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
      ⟨inferInstance, inferInstance, inferInstance⟩, inferInstance, inferInstance, ?_⟩
    change (matrixCoordinateMeasure da).IsAddHaarMeasure ∧ (matrixCoordinateMeasure da).Regular
    rw [hμA]
    exact ⟨inferInstance, inferInstance⟩
  · exact (unipotentProductMeasure_smul_column F r zScale⁻¹).symm
  · exact (reflectedQuotientMeasure_involutive (r + 1) F.Carrier quot).symm
  · exact ⟨inferInstance, hquot⟩
  · refine ⟨centralCompactNormalized_inv F r hzScale, ⟨1, le_rfl, ?_⟩⟩
    change dk B = ∏ i : Fin (r + 1), (dx i.succ).measure S
    rw [← rowCoordinateMeasure_box (fun i : Fin (r + 1) => dx i.succ) (fun _ => S),
      hxTail, ← rowCoordinateMeasure_const]
    conv_rhs =>
      rw [Measure.coe_nnreal_smul_apply, rowCoordinateMeasure_box, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    have hνPow : ν.measure S ^ (r + 1) ≠ 0 := pow_ne_zero _ hν₀.ne'
    have hcEq : (c : ℝ≥0∞) = dk B / ν.measure S ^ (r + 1) := by
      dsimp [c]
      rw [ENNReal.coe_div (pow_ne_zero _ (ENNReal.toNNReal_pos hν₀.ne' hν₁.ne).ne'),
        ENNReal.coe_pow, ENNReal.coe_toNNReal hdk₁.ne, ENNReal.coe_toNNReal hν₁.ne]
    rw [hcEq, ENNReal.div_mul_cancel hνPow (ENNReal.pow_lt_top hν₁).ne]
  · refine ⟨(iwasawaMeasureFromFactors_scale F r (e := e) hzScale).symm, ?_⟩
    change (e • generalLinearHaar F.Carrier (r + 1)) (𝒦[F, r + 2] : Set _) =
      (e • HarishChandraSchwartz.normalizedHaar 𝒦[F, r + 2]) Set.univ
    have h1 : generalLinearHaar F.Carrier (r + 1) (𝒦[F, r + 2] : Set _) = 1 := by
      rw [integralSubgroup_eq_conductor, generalLinearHaar_integralSubgroup]
    rw [Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply, h1, measure_univ]
  · refine ⟨?_, ?_, ?_, hCol⟩
    · change (dx 0).measure = fieldMeasureFromUnits T[F].shahidiAbsoluteValue dz
      have hdz : dz = c⁻¹ • dz₀ := by
        change (c⁻¹ * haarScalarFactor dz₀ (localMultiplicativeHaar F.Carrier)) •
          localMultiplicativeHaar F.Carrier = _
        rw [mul_smul, ← isMulLeftInvariant_eq_smul dz₀ (localMultiplicativeHaar F.Carrier)]
      have hZ : fieldMeasureFromUnits T[F].shahidiAbsoluteValue dz₀ = ν.measure :=
        fieldMeasureFromUnits_unitsMeasureFromField _ T[F].continuous_normalizedAbsHom
          _ (fun _ => rfl) _ (measure_singleton 0)
      rw [hx₀, hdz]
      simp only [← Measure.coe_nnreal_smul, fieldMeasureFromUnits_smul, hZ]
    · change IsRowSelfDualMeasure (ψ.scale (-1)) (rowCoordinateMeasure dx)
      rw [hx, isRowSelfDualMeasure_rowMeasure]
      exact (rowFourierCompatibility (ψ.scale (-1)) ν (r + 2) hν.scale_neg_one).2
    · change matrixCoordinateMeasure da = matrixMeasureFromGeneralLinear (r + 2)
        T[F].shahidiAbsoluteValue dg
      have hdg : weightedRestriction (r + 2) T[F].normalizedAbsHom μI = dg :=
        weightedRestriction_eq_rectangularHaarScalar F νI (r + 1)
      rw [hμA, ← hdg,
        matrixMeasureFromGeneralLinear_weightedRestriction _ T[F].continuous_normalizedAbsHom
          _ (fun _ => rfl), rectangularMeasure_restrict_generalLinear F νI]
  · exact (isEqualRankRadicalMeasureCompatible_iff _ _ _ _ _ _ _).mpr
      ⟨hμA.symm, rfl, congrArg (upperRadicalMeasure (r + 2) (r + 2)) hμA.symm, rfl⟩

end Langlands.Shahidi
