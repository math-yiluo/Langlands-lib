import Langlands.Shimura.Unitary.ClozelUnitaryConjugation
import Langlands.Shimura.Unitary.ClozelFiniteLevelIntermediate
import Langlands.Global.AdelicCanonicalProbabilityMeasure
import Langlands.Global.AdelicGroupPolish

/-! # The restriction estimate for the actual Harris quotients -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry MeasureTheory Set Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ) [Module.Finite ℚ A]
  (hD : D.IsDivision) (hpos : 3 ≤ r + 1 ∨ ∃ τ, τ ≠ C.distinguished)

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "T" => Gm (Spec R)
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ (T).toGrp G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Gf" => FiniteAdelicGroupPoints ℚ G
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "Δ" => canonicalRationalSubgroup ℚ U
local notation "X" => CanonicalQuotient ℚ G
local notation "Y" => CanonicalQuotient ℚ U
local notation "μ" => canonicalMeasure ℚ U
local notation "ν" => canonicalMeasure ℚ G
local notation "Bₐ" => CommAlgCat.of ℚ (Adeles ℚ)

open LeftCosetSpace

private theorem clozel_fiberConjugation (hU : IsConnectedReductive U) :
    ∀ a : Γ, ∃ e : Y ≃ₜ Y,
      MeasurePreserving e (canonicalProbabilityMeasure U) (canonicalProbabilityMeasure U) ∧
      ∀ u : Uₐ, LeftCosetSpace.mk Γ (unitary u * (a : Gₐ)) =
        subgroupFiberEval Γ Δ (unitary).toMonoidHom
          (D.clozelCanonicalUnitarySubgroup_le_comap hD) id 1 (e (LeftCosetSpace.mk Δ u)) := by
  let μ₀ := canonicalProbabilityMeasure U
  let haar := canonicalSubgroupHaarMeasure ℚ U centralSplitTorusCharacter hU
  have hΔ := isClosed_canonicalRationalSubgroup ℚ U centralSplitTorusCharacter hU
  letI : BorelSpace Y := canonicalQuotient_borelSpace ℚ U centralSplitTorusCharacter hU
  letI : T2Space Y := canonicalQuotient_t2Space ℚ U centralSplitTorusCharacter hU
  letI : IsProbabilityMeasure μ₀ := canonicalProbabilityMeasure_isProbabilityMeasure hU
  letI : LocallyCompactSpace Δ := hΔ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : SigmaCompactSpace Δ := hΔ.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  letI : haar.IsHaarMeasure := canonicalSubgroupHaarMeasure_isHaarMeasure ℚ U
    centralSplitTorusCharacter hU
  haveI : TopologicalSpace.PseudoMetrizableSpace Δ :=
    IsInducing.subtypeVal.pseudoMetrizableSpace
  haveI : haar.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure haar
  haveI : μ₀.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ₀
  apply subgroupAverageConjugation Γ Δ (unitary).toMonoidHom
    (D.clozelCanonicalUnitarySubgroup_le_comap hD) μ₀
  intro q
  let a := D.clozelAdelicUnitaryConjugation (q : Gₐ)⁻¹
  have ha : ∀ u : Uₐ, a u ∈ Δ ↔ u ∈ Δ :=
    D.clozelAdelicUnitaryConjugation_mem_canonicalSubgroup hD q⁻¹
  refine ⟨a, ha, measurePreserving_quotientAutomorphism_of_probability Δ hΔ haar μ₀
    (canonicalProbabilityMeasure_rightInvariant hU) a ha, fun u => ?_⟩
  change unitary (D.clozelAdelicUnitaryConjugation (q : Gₐ)⁻¹ u) = _
  rw [D.clozelAdelicUnitaryConjugation_apply, inv_inv]
  rfl

variable (L : Subgroup (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)) (hL : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ D.rationalGroupScheme)))

local notation "K" => L.map (ofFinite ℚ G).toMonoidHom
local notation "O" => D.clozelFiniteLevelOpenSubgroup C hpos L hL

private theorem clozel_openProduct (x : Gₐ) (hx : x ∈ O) :
    ∃ (q : Γ) (u : Uₐ) (s : (scalar).toMonoidHom.range) (k : K),
      x = (q : Gₐ) * (unitary u * s * k) := by
  obtain ⟨y, hy, k, hk, rfl⟩ := (D.mem_clozelFiniteLevelOpenSubgroup C hpos L hL x).mp hx
  obtain ⟨s, q, u, rfl⟩ := (D.mem_clozelIntermediateAdelicSubgroup y).mp hy
  let q' : Γ := ⟨rational ℚ G q, principal_le_rationalSubgroup ℚ G
    (canonicalRestrictionTorus ℚ G) (canonicalRestrictionComponent ℚ G) ⟨q, rfl⟩⟩
  have hsc (z : Gₐ) : Commute (scalar s) z :=
    commute_of_mem_center
      (AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis D.rationalInvolution
        ((algSpec R).obj (op Bₐ)) s) z
  refine ⟨q', u, ⟨scalar s, s, rfl⟩, ⟨ofFinite ℚ G k, k, hk, rfl⟩, ?_⟩
  change scalar s * rational ℚ G q * unitary u * ofFinite ℚ G k =
    rational ℚ G q * (unitary u * scalar s * ofFinite ℚ G k)
  rw [(hsc (rational ℚ G q)).eq, mul_assoc (rational ℚ G q), (hsc (unitary u)).eq]
  simp only [mul_assoc]

/-- The mass of the image of the intermediate subgroup enlarged by the finite level,
measured in the normalized canonical quotient of the similitudes. -/
def clozelFixedLevelRestrictionMass : ℝ :=
  fixedLevelRestrictionMass Γ (canonicalProbabilityMeasure G) O

/-- Restriction of continuous functions at a fixed level satisfies a square-integral
bound for the canonical measures of the Harris similitude and unitary groups. -/
theorem clozelFixedLevelRestriction_sqNorm_bound :
    let m := D.clozelFixedLevelRestrictionMass C hpos L hL
    0 < m ∧ ∀ f : C(X, ℂ),
      (∀ (s : AdelicGroupPoints ℚ (T).toGrp) (q : X),
        ‖f (rightTranslate Γ (scalar s) q)‖ = ‖f q‖) →
      (∀ (k : L) (q : X), f (rightTranslate Γ (ofFinite ℚ G k) q) = f q) →
      (m * (ν univ).toReal) *
          (∫ y, ‖f (D.clozelUnitaryQuotientMap hD y)‖ ^ 2 ∂μ) ≤
        (μ univ).toReal * ∫ q, ‖f q‖ ^ 2 ∂ν := by
  let hG := D.rationalGroupScheme_isConnectedReductive C
  let hU := D.rationalUnitaryGroupScheme_isConnectedReductive C
  let μ₀ := canonicalProbabilityMeasure U
  let ν₀ := canonicalProbabilityMeasure G
  let haar := canonicalSubgroupHaarMeasure ℚ G centralSplitTorusCharacter hG
  have hΓ := isClosed_canonicalRationalSubgroup ℚ G centralSplitTorusCharacter hG
  letI : CompactSpace Y := (D.compactCanonicalRationalQuotients C hD).1
  letI : CompactSpace X := (D.compactCanonicalRationalQuotients C hD).2
  letI : BorelSpace X := canonicalQuotient_borelSpace ℚ G centralSplitTorusCharacter hG
  letI : BorelSpace Y := canonicalQuotient_borelSpace ℚ U centralSplitTorusCharacter hU
  letI : T2Space X := canonicalQuotient_t2Space ℚ G centralSplitTorusCharacter hG
  letI : IsProbabilityMeasure μ₀ := canonicalProbabilityMeasure_isProbabilityMeasure hU
  letI : IsProbabilityMeasure ν₀ := canonicalProbabilityMeasure_isProbabilityMeasure hG
  letI : IsFiniteMeasure μ := canonicalMeasure_isFiniteMeasure hU
  letI : IsFiniteMeasure ν := canonicalMeasure_isFiniteMeasure hG
  letI : ν₀.IsOpenPosMeasure := canonicalProbabilityMeasure_isOpenPosMeasure hG
  letI : LocallyCompactSpace Γ := hΓ.isClosedEmbedding_subtypeVal.locallyCompactSpace
  letI : SigmaCompactSpace Γ := hΓ.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  letI : haar.IsHaarMeasure := canonicalSubgroupHaarMeasure_isHaarMeasure ℚ G
    centralSplitTorusCharacter hG
  haveI : TopologicalSpace.PseudoMetrizableSpace Γ :=
    IsInducing.subtypeVal.pseudoMetrizableSpace
  letI : haar.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure haar
  haveI : ν₀.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν₀
  let m := D.clozelFixedLevelRestrictionMass C hpos L hL
  change 0 < m ∧ _
  have hm : 0 < m := fixedLevelRestrictionMass_pos Γ ν₀ O
  refine ⟨hm, fun f hχ hk => ?_⟩
  have hχ' (s : (scalar).toMonoidHom.range) (q : X) :
      ‖f (rightTranslate Γ s q)‖ = ‖f q‖ := by
    obtain ⟨s, t, rfl⟩ := s
    exact hχ t q
  have hk' (k : K) (q : X) : f (rightTranslate Γ k q) = f q := by
    obtain ⟨k, t, ht, rfl⟩ := k
    exact hk ⟨t, ht⟩ q
  have hb := integral_sqNorm_subgroupQuotientMap_le Γ Δ (unitary).toMonoidHom
    (D.clozelCanonicalUnitarySubgroup_le_comap hD) μ₀ (D.clozel_fiberConjugation hD hU)
    (canonicalProbabilityMeasure_rightInvariant hU) hΓ haar ν₀
    (canonicalProbabilityMeasure_rightInvariant hG) (scalar).toMonoidHom.range K O
    (D.clozel_openProduct C hpos L hL) (unitary).continuous f hχ' hk'
  let u := (μ univ).toReal
  let g := (ν univ).toReal
  let a := ∫ y, ‖f (D.clozelUnitaryQuotientMap hD y)‖ ^ 2 ∂μ
  let b := ∫ q, ‖f q‖ ^ 2 ∂ν
  have hu : 0 < u := ENNReal.toReal_pos (canonicalMeasure_univ_pos hU).ne' (measure_ne_top μ _)
  have hg : 0 < g := ENNReal.toReal_pos (canonicalMeasure_univ_pos hG).ne' (measure_ne_top ν _)
  change m * (∫ y, ‖f (D.clozelUnitaryQuotientMap hD y)‖ ^ 2
    ∂canonicalProbabilityMeasure U) ≤ ∫ q, ‖f q‖ ^ 2 ∂canonicalProbabilityMeasure G at hb
  simp only [canonicalProbabilityMeasure, integral_smul_measure, ENNReal.toReal_inv,
    smul_eq_mul] at hb
  change m * (u⁻¹ * a) ≤ g⁻¹ * b at hb
  change (m * g) * a ≤ u * b
  calc
    (m * g) * a = (m * (u⁻¹ * a)) * (u * g) := by field_simp [hu.ne'] <;> ring
    _ ≤ (g⁻¹ * b) * (u * g) := mul_le_mul_of_nonneg_right hb (mul_nonneg hu.le hg.le)
    _ = u * b := by field_simp [hg.ne'] <;> ring

end Langlands.Shimura.CentralSimpleUnitaryData
