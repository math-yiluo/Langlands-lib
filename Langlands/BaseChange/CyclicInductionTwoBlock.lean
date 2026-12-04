import Langlands.BaseChange.CyclicInductionCharacter
import Langlands.BaseChange.CyclicInductionLeviHaar
import Langlands.BaseChange.CyclicInductionLeviTransfer
import Langlands.BaseChange.CyclicInductionParabolicWeights
import Langlands.BaseChange.SphericalConstantTermCyclicInduction
import Langlands.BaseChange.WeightedSphericalTwoBlockOrbitalDescent
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Local two-block descent of cyclic induction matching -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Langlands.GeneralLinear Langlands.JacquetLanglands
open Langlands.GodementJacquet.TwoBlock Langlands.RankinSelberg Langlands.HarmonicAnalysis
open Langlands.QuotientIntegration Langlands.Unramified _root_.Topology
open scoped NNReal

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime]

local instance inductionTwoBlockFieldMeasurable (K : PadicField p) : MeasurableSpace K.Carrier := borel _
local instance inductionTwoBlockFieldBorel (K : PadicField p) : BorelSpace K.Carrier := ⟨rfl⟩
local instance inductionTwoBlockGLLocallyCompact (K : PadicField p) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace K.Carrier n
local instance inductionTwoBlockGLSecondCountable (K : PadicField p) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n K.Carrier) :=
  LocalFieldTopology.generalLinear_secondCountableTopology K.Carrier n
local instance inductionTwoBlockGLHaarRightInvariant (K : PadicField p) (r : ℕ) :
    (generalLinearHaar K.Carrier r).IsMulRightInvariant := generalLinearHaarRightInvariant K.Carrier r

private theorem isClosed_twoBlockCentralizer (K : PadicField p) {n : ℕ} (g : GeneralLinear n K.Carrier) :
    IsClosed (glCentralizer g : Set (GeneralLinear n K.Carrier)) := by
  rw [glCentralizer_eq_centralizer]
  exact Set.isClosed_centralizer _

private theorem exists_sphericalCompatibleQuotient (K : PadicField p) {r : ℕ}
    (g : GeneralLinear (r + 1) K.Carrier) (μ : Measure (glCentralizer g))
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] :
    ∃ ν : Measure (LeftQuotient (glCentralizer g)),
      IsCompatible (glCentralizer g) (sphericalHaar K r) μ ν := by
  have hClosed := isClosed_twoBlockCentralizer K g
  let : LocallyCompactSpace (glCentralizer g) := hClosed.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer g) := IsEmbedding.subtypeVal.secondCountableTopology
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : (generalLinearHaar K.Carrier r).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  rw [sphericalHaar_eq_generalLinearHaar]
  exact compatibleMeasureExists _ hClosed _ μ

private theorem exists_sphericalCompatibleCentralizerHaar (K : PadicField p) {r : ℕ}
    (g : GeneralLinear (r + 1) K.Carrier) (hg : IsRegularSemisimple g) :
    ∃ (μ : Measure (glCentralizer g)) (ν : Measure (LeftQuotient (glCentralizer g))),
      μ.IsHaarMeasure ∧ ∃ hRight : μ.IsMulRightInvariant,
        letI := hRight
        IsCompatible (glCentralizer g) (sphericalHaar K r) μ ν := by
  let : LocallyCompactSpace (glCentralizer g) := (isClosed_twoBlockCentralizer K g).locallyCompactSpace
  let μ : Measure (glCentralizer g) := Measure.haar
  let : μ.IsHaarMeasure := inferInstance
  let hRight : μ.IsMulRightInvariant := ⟨fun t => by
    have heq : (· * t) = (t * ·) := funext fun s => glCentralizer_mul_comm hg s t
    rw [heq, map_mul_left_eq_self]⟩
  let : μ.IsMulRightInvariant := hRight
  obtain ⟨ν, hν⟩ := exists_sphericalCompatibleQuotient K g μ
  exact ⟨μ, ν, inferInstance, hRight, hν⟩

private theorem exists_inductionRectangleHaar (K : PadicField p) (m : Fin 2 → ℕ) :
    ∃ dx : Measure (Matrix (Fin (m 0 + 1)) (Fin (m 1 + 1)) K.Carrier),
      dx.IsAddHaarMeasure ∧ dx {x | ∀ i j, x i j ∈ (ValuativeRel.valuation K.Carrier).integer} = 1 := by
  let T := K.canonicalTopologicalData
  let : T2Space K.Carrier := T.fieldT2
  let : SecondCountableTopology K.Carrier := T.secondCountableTopology
  let O := (ValuativeRel.valuation K.Carrier).integer
  let C : TopologicalSpace.PositiveCompacts K.Carrier :=
    { carrier := O
      isCompact' := T.isCompact_integers
      interior_nonempty' := by
        rw [(Valuation.isOpen_integer (v := ValuativeRel.valuation K.Carrier)).interior_eq]
        exact ⟨0, O.zero_mem⟩ }
  let da := normalizedAdditiveHaar K.Carrier C
  exact ⟨rectangularMeasure da (m 0 + 1) (m 1 + 1), inferInstance,
    rectangularMeasure_entries_one da (m 0 + 1) (m 1 + 1) O Measure.addHaarMeasure_self⟩

theorem regularSemisimple_and_coprime_twoBlock_components {K : Type*} [Field K] {r : ℕ} {m : Fin 2 → ℕ}
    (h : ∑ i, (m i + 1) = r + 1) (L : (succBlockShape m h).Levi K)
    (hReg : IsRegularSemisimple ((succBlockShape m h).leviEmbedding K L)) :
    (∀ i, IsRegularSemisimple (L i)) ∧
      Pairwise fun i j => IsCoprime (L i).val.charpoly (L j).val.charpoly := by
  change ((succBlockShape m h).leviEmbedding K L).val.charpoly.Separable at hReg
  rw [charpoly_leviEmbedding, Fin.prod_univ_two] at hReg
  constructor
  · intro i
    fin_cases i
    · exact hReg.of_mul_left
    · exact hReg.of_mul_right
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hReg.isCoprime
    · exact hReg.isCoprime.symm
    · exact (hij rfl).elim

variable (F : PadicField.{u} p) (E : PadicField.{v} p)
  [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
  [FiniteDimensional F.Carrier E.Carrier]
  {d rG rH : ℕ} {mG mH : Fin 2 → ℕ} (b : Module.Basis (Fin d) F.Carrier E.Carrier)
  (hG : ∑ i, (mG i + 1) = rG + 1) (hH : ∑ i, (mH i + 1) = rH + 1)

local notation "BG" => succBlockShape mG hG
local notation "BH" => succBlockShape mH hH

/-- Spherical matching for the two inducing blocks implies matching at their
Levi embedding, with the Haar normalizations and transfer factor of cyclic induction. -/
def CyclicInductionTwoBlockAt (hn : rG + 1 = (rH + 1) * d)
    (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (BH).Levi E.Carrier) : Prop :=
  let γ := (BH).leviEmbedding E.Carrier L
  F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
  ∀ (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier), IsCyclicAlgebra σ d →
  ∀ (κ : F.Carrierˣ →* Circle), κ.ker = LocalClassField.normSubgroup F.Carrier E.Carrier →
  ∀ (e : E.Carrier) (eBlock : Fin 2 → E.Carrier),
    LocalField.residueNormalizedAbsoluteValue E.Carrier e = 1 →
    σ e = (-1) ^ ((rH + 1) * (d - 1)) * e →
    (∀ i, LocalField.residueNormalizedAbsoluteValue E.Carrier (eBlock i) = 1) →
    (∀ i, σ (eBlock i) = (-1) ^ ((mH i + 1) * (d - 1)) * eBlock i) →
  ∀ (B : SphericalHeckeAlgebra F rG →ₐ[ℂ] SphericalHeckeAlgebra E rH)
    (BBlock : ∀ i, SphericalHeckeAlgebra F (mG i) →ₐ[ℂ] SphericalHeckeAlgebra E (mH i)),
    IsUnramifiedInductionHeckeHom F E d rG rH B →
    (∀ i, IsUnramifiedInductionHeckeHom F E d (mG i) (mH i) (BBlock i)) →
    IsRegularSemisimple (restrictionEmbedding b (rH + 1) γ) →
    (∀ i (φ : SphericalHeckeAlgebra F (mG i)),
      KappaMatchAtRank F E b (hBlocks i) κ σ (eBlock i) (sphericalHaar F (mG i))
        (sphericalHaar E (mH i)) ⇑φ ⇑(BBlock i φ) (L i)) →
    ∀ φ : SphericalHeckeAlgebra F rG,
      KappaMatchAtRank F E b hn κ σ e (sphericalHaar F rG) (sphericalHaar E rH) ⇑φ ⇑(B φ) γ

set_option maxHeartbeats 4500000 in
include hG in
theorem cyclicInductionTwoBlockAt (hn : rG + 1 = (rH + 1) * d)
    (hBlocks : ∀ i, mG i + 1 = (mH i + 1) * d) (L : (BH).Levi E.Carrier) :
    CyclicInductionTwoBlockAt F E b hH hn hBlocks L := by
  classical
  intro he σ hσ κ hκ e eBlock heU heSig hBlkU hBlkSig B BBlock hB hBBlock hReg hBlock φ
  let γ := (BH).leviEmbedding E.Carrier L
  let LG := restrictionLeviComponents b hG hH hBlocks L
  let g := (BG).leviEmbedding F.Carrier LG
  let ρ := restrictionEmbeddingAtRank b hn
  have hρ : ρ γ = g := by
    change (GeneralLinear.reindex (R := F.Carrier) (finCongr hn)).symm
      (restrictionEmbedding b (rH + 1) ((BH).leviEmbedding E.Carrier L)) = _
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
    inductionTransferFactor b κ σ e γ * kappaOrbitalIntegral κ (ρ γ) νG ⇑φ = TraceFormula.orbitalIntegral γ νH ⇑(B φ)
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
  have hMatchB (i : Fin 2) (f : SphericalHeckeAlgebra F (mG i)) :
      inductionTransferFactor b κ σ (eBlock i) (L i) * kappaOrbitalIntegral κ (LG i) (νGi i) ⇑f =
        TraceFormula.orbitalIntegral (L i) (νHi i) ⇑(BBlock i f) := by
    refine @hBlock i f (μHi i) inferInstance inferInstance (μGi i)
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
  obtain ⟨N, α, β, hCTG⟩ := exists_twoBlock_sphericalConstantTerm_expansion F hG φ dxG
  have hCTH := sphericalConstantTerm_cyclicInduction F E hG hH dxG dxH hdxG hdxH
    d hn hBlocks B (BBlock 0) (BBlock 1) hB (hBBlock 0) (hBBlock 1) φ N α β hCTG
  have hOH := orbitalIntegral_twoBlock_of_expansion E hH L hRegH hRegHBlock hCopH μHi νHi
    (fun i => (hμHi i).2.choose_spec) μTH νH hνH c hc hScaleH dxH hdxH (B φ)
    (fun j => BBlock 0 (α j)) (fun j => BBlock 1 (β j)) hCTH
  have hOG := weightedSphericalTwoBlockOrbitalDescentAt F hG κ LG
    (continuous_kappa_of_unramified F E κ he hκ)
    (fun _ hg => kappa_det_eq_one_of_mem_sphericalOpenSubgroup F E κ he hκ hg)
    hRegG hRegGBlock hCopG hWeight hWeightB μGi νGi hνGi μTG νG hνG c hc hScaleG dxG hdxG φ N α β hCTG
  let Δ := inductionTransferFactor b κ σ e γ
  let Δi (i : Fin 2) := inductionTransferFactor b κ σ (eBlock i) (L i)
  let w₀ (j : Fin N) := kappaOrbitalIntegral κ (LG 0) (νGi 0) ⇑(α j)
  let w₁ (j : Fin N) := kappaOrbitalIntegral κ (LG 1) (νGi 1) ⇑(β j)
  let DFG : ℂ := ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue F.Carrier
      (relativeParabolicDiscriminant BG F.Carrier LG)))⁻¹ : ℝ)
  let DFH : ℂ := ((Real.sqrt (LocalField.residueNormalizedAbsoluteValue E.Carrier
      (relativeParabolicDiscriminant BH E.Carrier L)))⁻¹ : ℝ)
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
  change Δ * kappaOrbitalIntegral κ g νG ⇑φ = TraceFormula.orbitalIntegral γ νH ⇑(B φ)
  rw [hOG, hOH, hG', hH']
  simp_rw [← hMatchB 0, ← hMatchB 1]
  change Δ * ((a * DFG) * ∑ j, w₀ j * w₁ j) =
    (a * DFH) * ∑ j, (Δi 0 * w₀ j) * (Δi 1 * w₁ j)
  calc
    _ = a * (Δ * DFG) * ∑ j, w₀ j * w₁ j := by ring
    _ = (a * DFH) * ((Δi 0 * Δi 1) * ∑ j, w₀ j * w₁ j) := by
      rw [hD]
      ring
    _ = _ := by
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

end Langlands.BaseChange
