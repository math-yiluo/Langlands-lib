import Langlands.BaseChange.CyclicInductionTwoBlock

/-! # Two-block descent for the cyclic unit identity -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange Correspondence Langlands.RankinSelberg.TwoBlockJacquet
open MeasureTheory MeasureTheory.Measure Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.GodementJacquet.TwoBlock Langlands.RankinSelberg Langlands.HarmonicAnalysis
open Langlands.QuotientIntegration Langlands.Unramified _root_.Topology
open scoped NNReal

open private equal_productSums_of_satake_values concatenateBlockParameters
  concatenateBlockParameters_left concatenateBlockParameters_right
  from Langlands.BaseChange.SphericalConstantTermCyclicInduction
open private isClosed_twoBlockCentralizer exists_sphericalCompatibleQuotient
  exists_sphericalCompatibleCentralizerHaar exists_inductionRectangleHaar
  from Langlands.BaseChange.CyclicInductionTwoBlock

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {p : ℕ} [Fact p.Prime]

local instance inductionTwoBlockFieldMeasurable (K : PadicField p) : MeasurableSpace K.Carrier := borel _
local instance inductionTwoBlockFieldBorel (K : PadicField p) : BorelSpace K.Carrier := ⟨rfl⟩

set_option maxHeartbeats 1000000 in
private theorem unitConstantTerm (K : PadicField.{0} p) {r : ℕ} {m : Fin 2 → ℕ}
    (h : ∑ i, (m i + 1) = r + 1)
    (dx : Measure (Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) K.Carrier)) [dx.IsAddHaarMeasure]
    (hdx : dx {x | ∀ i j, x i j ∈ (ValuativeRel.valuation K.Carrier).integer} = 1)
    (L : (succBlockShape m h).Levi K.Carrier) :
    (K.canonicalTopologicalData.leviHalfModulus (succBlockShape m h) L : ℂ) *
      (∫ x, (1 : SphericalHeckeAlgebra K r) (parabolicPoint h (L, x)) ∂dx) =
      ∑ _ : Fin 1, (1 : SphericalHeckeAlgebra K (m 0)) (L 0) *
        (1 : SphericalHeckeAlgebra K (m 1)) (L 1) := by
  obtain ⟨N, α, β, hCT⟩ := exists_twoBlock_sphericalConstantTerm_expansion K h 1 dx
  refine (hCT L).trans (equal_productSums_of_satake_values K α β
    (fun _ : Fin 1 => 1) (fun _ => 1) ?_ (L 0) (L 1))
  intro z₀ z₁ ω₀ ω₁ h₀ h₁
  let z := concatenateBlockParameters h z₀ z₁
  obtain ⟨ω, hω⟩ := (satakeCharacter p K r).1 (Eigenvalues.ofTuple z)
  have he := satakeCharacter_eq_sum_of_twoBlock_constantTerm K h dx hdx 1 α β hCT
    z ω ω₀ ω₁ hω ((concatenateBlockParameters_left h z₀ z₁).symm ▸ h₀)
    ((concatenateBlockParameters_right h z₀ z₁).symm ▸ h₁)
  rw [← he]
  simp

/-- Two-block cyclic matching for units requires matching only for the two smaller units. -/
def KPCyclicTwoBlockUnit {p : ℕ} [Fact p.Prime] (F E : PadicField.{0} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    {d rG rH : ℕ} {mG mH : Fin 2 → ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)
    (hH : ∑ i, (mH i + 1) = rH + 1) (hn : rG + 1 = (rH + 1) * d)
    (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (succBlockShape mH hH).Levi E.Carrier) : Prop :=
  let γ := (succBlockShape mH hH).leviEmbedding E.Carrier L
  F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
  ∀ (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier), IsCyclicAlgebra σ d →
  ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
  ∀ (e : E.Carrier) (eBlock : Fin 2 → E.Carrier),
    LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
    σ e = (-1) ^ ((rH + 1) * (d - 1)) * e →
    (∀ i, LocalField.residueNormalizedAbsoluteValue E.Carrier (eBlock i) = 1) →
    (∀ i, σ (eBlock i) = (-1) ^ ((mH i + 1) * (d - 1)) * eBlock i) →
    IsRegularSemisimple (restrictionEmbedding b (rH + 1) γ) →
    (∀ i, KappaMatchAtRank F E b (hBlocks i) κ σ (eBlock i) (sphericalHaar F (mG i))
      (sphericalHaar E (mH i)) ⇑(1 : SphericalHeckeAlgebra F (mG i))
      ⇑(1 : SphericalHeckeAlgebra E (mH i)) (L i)) →
    KappaMatchAtRank F E b hn κ σ e (sphericalHaar F rG) (sphericalHaar E rH)
      ⇑(1 : SphericalHeckeAlgebra F rG) ⇑(1 : SphericalHeckeAlgebra E rH) γ

variable (F : PadicField.{0} p) (E : PadicField.{0} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]
  {d rG rH : ℕ} {mG mH : Fin 2 → ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)
  (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)

set_option maxHeartbeats 4500000 in
include hG in
theorem kpCyclicTwoBlockUnit (hn : rG + 1 = (rH + 1) * d)
    (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (succBlockShape mH hH).Levi E.Carrier) :
    KPCyclicTwoBlockUnit F E b hH hn hBlocks L := by
  classical
  intro he σ hσ κ hκ e eBlock heU heSig hBlkU hBlkSig hReg hBlock
  let φ : SphericalHeckeAlgebra F rG := 1
  let ψ : SphericalHeckeAlgebra E rH := 1
  let γ := (succBlockShape mH hH).leviEmbedding E.Carrier L
  let LG := restrictionLeviComponents b hG hH hBlocks L
  let g := (succBlockShape mG hG).leviEmbedding F.Carrier LG
  let ρ := restrictionEmbeddingAtRank b hn
  have hρ : ρ γ = g := by
    change (GeneralLinear.reindex (R := F.Carrier) (finCongr hn)).symm
      (restrictionEmbedding b (rH + 1) ((succBlockShape mH hH).leviEmbedding E.Carrier L)) = _
    rw [restrictionEmbedding_leviEmbedding b hG hH hn hBlocks, MulEquiv.symm_apply_apply]
  have hRegH : IsRegularSemisimple γ := by
    have h := (separable_charpoly_entrywiseAut_of_regular_restriction b hσ γ hReg).1
      (⟨0, hσ.pos⟩ : Fin d)
    simpa only [pow_zero, entrywiseAut_one_apply] using h
  have hRegG : IsRegularSemisimple g := hρ ▸ (isRegularSemisimple_restrictionEmbeddingAtRank b hn γ).mpr hReg
  obtain ⟨hRegHBlock, hCopH⟩ := regularSemisimple_and_coprime_twoBlock_components hH L hRegH
  obtain ⟨hRegGBlock, hCopG⟩ := regularSemisimple_and_coprime_twoBlock_components hG LG hRegG
  have hRegB (i : Fin 2) : IsRegularSemisimple (restrictionEmbedding b (mH i + 1) (L i)) :=
    (isRegularSemisimple_restrictionEmbeddingAtRank b (hBlocks i) (L i)).mp (hRegGBlock i)
  have hWeight : ∀ t ∈ glCentralizer g, (κ.comp GeneralLinear.determinant) t = 1 := by
    rw [← hρ]
    exact kappa_det_eq_one_of_mem_centralizer_restrictionEmbeddingAtRank b hn κ hκ γ hReg
  have hWeightB (i : Fin 2) : ∀ t ∈ glCentralizer (LG i), (κ.comp GeneralLinear.determinant) t = 1 :=
    kappa_det_eq_one_of_mem_centralizer_restrictionEmbeddingAtRank b (hBlocks i) κ hκ (L i) (hRegB i)
  unfold KappaMatchAtRank
  change ∀ (μTH : Measure (glCentralizer γ)) [μTH.IsHaarMeasure] [μTH.IsMulRightInvariant]
    (μTG : Measure (glCentralizer (ρ γ))) [μTG.IsHaarMeasure] [μTG.IsMulRightInvariant]
    (νH : Measure (LeftQuotient (glCentralizer γ)))
    (νG : Measure (LeftQuotient (glCentralizer (ρ γ)))),
    IsCompatible _ (sphericalHaar E rH) μTH νH → IsCompatible _ (sphericalHaar F rG) μTG νG →
    Measure.map (fun t : glCentralizer γ => ρ t.val) μTH = Measure.map Subtype.val μTG →
    inductionTransferFactor b κ σ e γ * kappaOrbitalIntegral κ (ρ γ) νG ⇑φ = TraceFormula.orbitalIntegral γ νH ⇑ψ
  rw [hρ]
  intro μTH _ _ μTG _ _ νH νG hνH hνG hCommon
  choose μHi νHi hμHi using fun i => exists_sphericalCompatibleCentralizerHaar E (L i) (hRegHBlock i)
  let : ∀ i, (μHi i).IsHaarMeasure := fun i => (hμHi i).1
  let : ∀ i, (μHi i).IsMulRightInvariant := fun i => (hμHi i).2.choose
  let ei (i : Fin 2) := restrictionCentralizerAtRankContinuousMulEquiv F E b (hBlocks i) (L i) (hRegB i)
  let μGi (i : Fin 2) : Measure (glCentralizer (LG i)) := Measure.map (ei i) (μHi i)
  let : ∀ i, (μGi i).IsHaarMeasure := fun i => (ei i).isHaarMeasure_map (μHi i)
  let : ∀ i, (μGi i).IsMulRightInvariant := fun i => isMulRightInvariant_map (ei i) (μHi i)
  choose νGi hνGi using fun i => exists_sphericalCompatibleQuotient F (LG i) (μGi i)
  let : ∀ i, LocallyCompactSpace (glCentralizer (L i)) := fun i =>
    (isClosed_twoBlockCentralizer E (L i)).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (glCentralizer (L i)) := fun _ =>
    IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, LocallyCompactSpace (glCentralizer (LG i)) := fun i =>
    (isClosed_twoBlockCentralizer F (LG i)).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (glCentralizer (LG i)) := fun _ =>
    IsEmbedding.subtypeVal.secondCountableTopology
  let eH := ordinaryLeviCentralizerEquiv E hH L hCopH
  let eG := ordinaryLeviCentralizerEquiv F hG LG hCopG
  let μH₀ := Measure.map eH (finTwoSubgroupMeasure (fun i => glCentralizer (L i)) (μHi 0) (μHi 1))
  let μG₀ := Measure.map eG (finTwoSubgroupMeasure (fun i => glCentralizer (LG i)) (μGi 0) (μGi 1))
  let : μH₀.IsHaarMeasure := eH.isHaarMeasure_map _
  let : LocallyCompactSpace (glCentralizer γ) := (isClosed_twoBlockCentralizer E γ).locallyCompactSpace
  let : SecondCountableTopology (glCentralizer γ) := IsEmbedding.subtypeVal.secondCountableTopology
  let c := haarScalarFactor μTH μH₀
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure μTH μH₀).ne'
  have hScaleH : μTH = c • μH₀ := isMulLeftInvariant_eq_smul _ _
  have hProd : Measure.map (fun t : glCentralizer γ => ρ t.val) μH₀ =
      Measure.map (fun t : glCentralizer g => t.val) μG₀ :=
    cyclicInductionLeviHaar F E b hG hH hn hBlocks L hRegB hCopH hCopG μHi
  have hScaleG : μTG = c • μG₀ := by
    let j := (isClosed_twoBlockCentralizer F g).isClosedEmbedding_subtypeVal.measurableEmbedding
    have ht : Measurable (fun t : glCentralizer γ => ρ t.val) :=
      ((GeneralLinear.reindexContinuous (R := F.Carrier) (finCongr hn)).symm.continuous.comp
        ((isClosedEmbedding_padicRestrictionEmbedding F E b).continuous.comp continuous_subtype_val)).measurable
    apply j.map_injective
    change Measure.map (fun t : glCentralizer g => t.val) μTG = _
    rw [← hCommon, hScaleH, Measure.map_smul _ ht.aemeasurable, hProd,
      Measure.map_smul _ j.measurable.aemeasurable]
    rfl
  have hMatchB (i : Fin 2) :
      inductionTransferFactor b κ σ (eBlock i) (L i) *
        kappaOrbitalIntegral κ (LG i) (νGi i) ⇑(1 : SphericalHeckeAlgebra F (mG i)) =
        TraceFormula.orbitalIntegral (L i) (νHi i) ⇑(1 : SphericalHeckeAlgebra E (mH i)) := by
    refine @hBlock i (μHi i) inferInstance inferInstance (μGi i)
      ((ei i).isHaarMeasure_map (μHi i)) (isMulRightInvariant_map (ei i) (μHi i))
      (νHi i) (νGi i) (hμHi i).2.choose_spec (hνGi i) ?_
    change Measure.map _ (μHi i) = Measure.map _ (Measure.map (ei i) (μHi i))
    refine Eq.trans ?_ (Measure.map_map measurable_subtype_coe (ei i).continuous.measurable).symm
    congr 1
    funext t
    exact (restrictionCentralizerAtRankContinuousMulEquiv_val F E b (hBlocks i) _ _ t).symm
  obtain ⟨dxG, hdxGi, hdxG⟩ := exists_inductionRectangleHaar F mG
  obtain ⟨dxH, hdxHi, hdxH⟩ := exists_inductionRectangleHaar E mH
  let : dxG.IsAddHaarMeasure := hdxGi
  let : dxH.IsAddHaarMeasure := hdxHi
  have hOH := orbitalIntegral_twoBlock_of_expansion E hH L hRegH hRegHBlock hCopH μHi νHi
    (fun i => (hμHi i).2.choose_spec) μTH νH hνH c hc hScaleH dxH hdxH ψ
    (fun _ : Fin 1 => 1) (fun _ => 1) (unitConstantTerm E hH dxH hdxH)
  have hOG := weightedSphericalTwoBlockOrbitalDescentAt F hG κ LG
    (continuous_kappa_of_unramified F E κ he hκ)
    (fun _ hg => kappa_det_eq_one_of_mem_sphericalOpenSubgroup F E κ he hκ hg)
    hRegG hRegGBlock hCopG hWeight hWeightB μGi νGi hνGi μTG νG hνG c hc hScaleG dxG hdxG φ
      1 (fun _ => 1) (fun _ => 1) (unitConstantTerm F hG dxG hdxG)
  let Δ := inductionTransferFactor b κ σ e γ
  let Δi (i : Fin 2) := inductionTransferFactor b κ σ (eBlock i) (L i)
  let DFG : ℂ := ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue F.Carrier
      (relativeParabolicDiscriminant (succBlockShape mG hG) F.Carrier LG)))⁻¹ : ℝ)
  let DFH : ℂ := ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E.Carrier
      (relativeParabolicDiscriminant (succBlockShape mH hH) E.Carrier L)))⁻¹ : ℝ)
  let a := ((c : ℝ) : ℂ)⁻¹
  have hD : Δ * DFG = DFH * (Δi 0 * Δi 1) :=
    cyclicInductionLeviTransfer p F E he d rG rH b σ hσ κ hκ mG mH hG hH hn hBlocks L
      hRegH hReg hRegG hRegHBlock hRegGBlock hRegB e eBlock heU heSig hBlkU hBlkSig
  have hG' : ordinaryTwoBlockOrbitalFactor F hG LG c = a * DFG := by
    unfold a DFG
    rw [Complex.ofReal_inv, ordinaryTwoBlockOrbitalFactor_eq_discriminant hG F LG hRegG]
  have hH' : ordinaryTwoBlockOrbitalFactor E hH L c = a * DFH := by
    unfold a DFH
    rw [Complex.ofReal_inv, ordinaryTwoBlockOrbitalFactor_eq_discriminant hH E L hRegH]
  change Δ * kappaOrbitalIntegral κ g νG ⇑φ = TraceFormula.orbitalIntegral γ νH ⇑ψ
  rw [hOG, hOH, hG', hH']
  simp only [Fin.sum_univ_one, ← hMatchB 0, ← hMatchB 1]
  rw [← mul_assoc, mul_left_comm Δ a, hD]
  ring

end Langlands.KazhdanPatterson
