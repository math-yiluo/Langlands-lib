import Langlands.Endoscopy.CoTempered.FlagSliceChart
import Langlands.Representation.Plancherel.StandardIntertwiningModulus

/-! # The Jacobians on a stable complement and on its radical -/

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal ComplexConjugate
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.SliceChart
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open OrderedSubgroupFactorization Haar QuotientIntegration FlagLiftProducts HaarModulus
universe g
set_option maxHeartbeats 1100000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {M : Subgroup G} (P Q : LeviParabolic M)

/-- The normalizer action on the target radical stabilizes the complement. -/
def Stable (D : SliceChart P.N Q.N) : Prop :=
  ∀ (m : M) (x : Q.N), normalizerConj Q.N ⟨m,Q.split.levi_le_normalizer m.2⟩ x ∈ D.X ↔ x ∈ D.X

/-- The full radical character. -/
def modulus : M →* ℝ≥0ˣ := closedRestrictCharacter Q.N Q.closed M Q.split.levi_le_normalizer

/-- The character belonging to the common factor in the two products. -/
def common : M →* ℝ≥0ˣ := closedRestrictCharacter (P.N ⊓ Q.N) (P.closed.inter Q.closed) M
  (levi_le_normalizer_intersection P.split Q.split)

theorem continuous_modulus : Continuous (modulus Q) := by
  let χ := modulus Q
  have ho : IsOpen (χ.ker : Set M) := isOpen_ker_closedRestrictCharacter _ _ _ _
  let : DiscreteTopology (M ⧸ χ.ker) := QuotientGroup.discreteTopology ho
  exact (continuous_of_discreteTopology (f := QuotientGroup.lift χ.ker χ le_rfl)).comp
    QuotientGroup.continuous_mk

theorem compact {K : OpenSubgroup G} (hK : IsCompact (K : Set G)) (m : M) (hm : (m : G) ∈ K) :
    (modulus Q m : ℝ≥0) = 1 := by
  let := Q.closed.locallyCompactSpace
  let J := compactOpenPreimage K Q.N.subtype Q.closed.isClosedEmbedding_subtypeVal
  have he : normalizerConj Q.N ⟨m,Q.split.levi_le_normalizer m.2⟩ ⁻¹' (J : Set Q.N) = J := by
    ext u
    change (m : G) * (u : G) * (m : G)⁻¹ ∈ K ↔ (u : G) ∈ K
    exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (H := K.toSubgroup) hm) u).symm
  exact congrArg Units.val (normalizerCharacter_eq_one_of_preimage Q.N J
    (compactOpenPreimage_isCompact K hK Q.N.subtype Q.closed.isClosedEmbedding_subtypeVal) _ he)

theorem unimodular (cov : ∀ u : Q.N, ∃ U : OpenSubgroup Q.N, IsCompact (U : Set Q.N) ∧ u ∈ U) :
    IsUnimodularModulus Q.N Q.closed := by
  let := Q.closed.locallyCompactSpace
  intro u
  obtain ⟨U,hU,hu⟩ := cov u
  apply normalizerCharacter_eq_one_of_preimage Q.N U hU
  ext v
  change u * v * u⁻¹ ∈ U ↔ v ∈ U
  exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer (H := U.toSubgroup) hu) v).symm

variable [MeasurableSpace G] [BorelSpace G]
attribute [local instance] domainMeasurable domainBorel
local notation "α₀" => fun m : M => normalizerConj Q.N ⟨m,Q.split.levi_le_normalizer m.2⟩
local notation "I₀" => P.N.subgroupOf Q.N

/-- The two positive half characters multiply to the common character. -/
theorem half (sq : SquaredModulusCompatibility P.split P.closed Q.split Q.closed) (m : M) :
    conj (P.toParabolic.half.toMonoidHom ⟨m,P.split.levi_le m.2⟩ : ℂ) *
        (Q.toParabolic.half.toMonoidHom ⟨m,Q.split.levi_le m.2⟩ : ℂ) =
      (((common P Q m : ℝ≥0) : ℝ) : ℂ) := by
  have he : (modulus P m : ℝ≥0) * (modulus Q m : ℝ≥0) = (common P Q m : ℝ≥0) ^ 2 :=
    (squaredModulusCompatibility_iff P.split P.closed Q.split Q.closed).mp sq m
  have hs : NNReal.sqrt (modulus P m : ℝ≥0) * NNReal.sqrt (modulus Q m : ℝ≥0) =
      (common P Q m : ℝ≥0) := by rw [← NNReal.sqrt_mul,he,NNReal.sqrt_sq]
  change conj ((NNReal.sqrt (modulus P m : ℝ≥0) : ℝ) : ℂ) *
    ((NNReal.sqrt (modulus Q m : ℝ≥0) : ℝ) : ℂ) = _
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← NNReal.coe_mul,hs]

/-- Haar measure under inverse conjugation on the whole radical. -/
theorem radical (ν : Measure Q.N) [ν.IsHaarMeasure] [ν.Regular] (m : M)
    (F : G → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ u : Q.N, F ((m : G)⁻¹ * u * m) ∂ν = (modulus Q m : ℝ≥0) * ∫⁻ u : Q.N, F u ∂ν := by
  let := Q.closed.locallyCompactSpace
  let e := ((α₀) m).toHomeomorph.toMeasurableEquiv
  have he : (modulus Q m : ℝ≥0) = mulEquivHaarChar ((α₀) m) :=
    SiegelSetMeasure.mulEquivHaarChar_congr (@BorelSpace.mk Q.N _ (borel Q.N) rfl) inferInstance _
  have h : Measurable (fun u : Q.N => F u) := hF.comp measurable_subtype_coe
  change ∫⁻ u, F ((e.symm u : Q.N) : G) ∂ν = _
  rw [← lintegral_map h e.symm.measurable,e.map_symm,he]
  change ∫⁻ u, F (u : Q.N) ∂ν.comap ((α₀) m) = _
  rw [← mulEquivHaarChar_smul_eq_comap ν ((α₀) m),lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul]

variable [T2Space G] {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
  (cov : CoveredPair P Q) (c : ℝ≥0) (hc : c ≠ 0)
  (D : SliceChart P.N Q.N) (hs : Stable P Q D)
local notation "ξ" => flagVolume K hK P.N Q.N P.closed Q.closed cov.1 cov.2 c
local notation "q₀" => factorQuotientHomeomorph (I₀) Subtype.val D.chart D.mul
local notation "e₀" => quotientConjugation P.split Q.N Q.split.levi_le_normalizer
local notation "δ₀" => fun m : M => (modulus Q m : ℝ≥0) / (common P Q m : ℝ≥0)

include hc in
private theorem quotient_map (m : M) : (ξ).map ((e₀) m).symm = (δ₀) m • (ξ) := by
  let := Q.closed.locallyCompactSpace
  let := sourceIntersectionHaar_rightInvariant_of_cover K hK P.N Q.N P.closed Q.closed cov.1
  let := sourceSubgroupHaar_rightInvariant_of_cover K hK Q.N Q.closed cov.2
  have hμ : IsHaarMeasure (c • subgroupCompactOpenHaar K hK Q.N Q.closed) :=
    IsHaarMeasure.smul _ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  have hν := flagVolume_compatible K hK P.N Q.N P.closed Q.closed cov.1 cov.2 c hc
  have h := quotientConjugation_map P.split P.closed Q.N Q.split.levi_le_normalizer
    (ξ) (c • subgroupCompactOpenHaar K hK Q.N Q.closed)
    (sourceIntersectionHaar K hK P.N Q.N P.closed Q.closed) hν m
  have he : quotientConjugationModulus P.split P.closed Q.N Q.split.levi_le_normalizer m = (δ₀) m := by
    unfold quotientConjugationModulus
    exact congrArg₂ (· / ·) (SiegelSetMeasure.mulEquivHaarChar_congr
      inferInstance (@BorelSpace.mk Q.N _ (borel Q.N) rfl) _) (intersection_haarChar P.split P.closed Q.split Q.closed m)
  rw [he] at h
  have hn : (δ₀) m ≠ 0 := div_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  have hv : (δ₀) m • (ξ).map ((e₀) m) = ξ := by
    rw [h]
    exact smul_inv_smul₀ hn (ξ)
  calc
    _ = ((δ₀) m • (ξ).map ((e₀) m)).map ((e₀) m).symm := congrArg _ hv.symm
    _ = _ := by rw [Measure.map_smul _ ((e₀) m).symm.measurable.aemeasurable,
      Measure.map_map ((e₀) m).symm.measurable ((e₀) m).measurable,
      Homeomorph.symm_comp_self,Measure.map_id]

include hs hc in
/-- The inverse conjugation factor on the stable complement is the
radical character divided by the common character. -/
theorem slice (ν : Measure D.X) (hq : MeasurePreserving (q₀) ν ξ)
    (m : M) (F : G → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : D.X, F ((m : G)⁻¹ * x.val.val * m) ∂ν = (δ₀) m * ∫⁻ x : D.X, F x.val.val ∂ν := by
  let f : QuotientSpace (U := P.N) Q.N → ℝ≥0∞ := fun t => F ((q₀).symm t).val.val
  have hf : Measurable f := hF.comp (measurable_subtype_coe.comp
    (measurable_subtype_coe.comp (q₀).symm.measurable))
  have he : ∀ x : D.X, ((e₀) m).symm ((q₀) x) =
      (q₀) ((subgroupAutomorphism D.X ((α₀) m) (hs m)).symm x) := fun _ => rfl
  have h := hq.lintegral_comp (hf.comp ((e₀) m).symm.measurable)
  simp only [Function.comp_apply] at h
  rw [← lintegral_map hf ((e₀) m).symm.measurable,quotient_map P Q hK cov c hc,
    lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul,← hq.lintegral_comp hf] at h
  simp only [he,f,Homeomorph.symm_apply_apply] at h
  exact h

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.SliceChart
