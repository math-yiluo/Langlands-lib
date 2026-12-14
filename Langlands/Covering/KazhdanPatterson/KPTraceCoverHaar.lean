import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.KazhdanPatterson.KPTraceCoverGrowth
import Langlands.Covering.KazhdanPatterson.KPCentralizerUnimodularity
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Compatible measures for smoothing on the covering automorphic quotient -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe w z
open scoped CategoryTheory.MonObj NNReal
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global LeftCosetSpace Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped ENNReal

namespace Langlands.KazhdanPatterson

open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set

section Measures
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]

private theorem rightInvariant_open_center (h : (Subgroup.center G : Set G) ∈ 𝓝 1)
    (vol : Measure G) [vol.IsHaarMeasure] : vol.IsMulRightInvariant := by
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one _ vol
  intro a
  obtain ⟨U, ⟨hU, h1⟩, hsub⟩ := compact_basis_nhds (1 : G) |>.mem_iff.mp h
  have hm : 0 < vol U := measure_pos_of_mem_nhds vol hU
  have he : (· * a) ⁻¹' U = (a * ·) ⁻¹' U := by
    ext x
    change x * a ∈ U ↔ a * x ∈ U
    constructor
    · intro hx
      have he := Subgroup.mem_center_iff.mp (hsub hx) a
      rw [← mul_assoc] at he
      rwa [mul_right_cancel he]
    · intro hx
      have he := Subgroup.mem_center_iff.mp (hsub hx) a
      rw [mul_assoc] at he
      rwa [(mul_left_cancel he).symm]
  have heq : (vol.map (· * a)) U = vol U := by
    rw [Measure.map_apply (measurable_mul_const _) h1.measurableSet, he,
      measure_preimage_mul]
  rw [ModularCharacter.map_mul_right_eq_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at heq
  apply ENNReal.coe_injective
  rw [ENNReal.coe_one]
  exact (ENNReal.mul_left_inj hm.ne' h1.measure_lt_top.ne).mp (heq.trans (one_mul _).symm)

/-- A fixed quotient normalization determines a compatible normalization of
subgroup Haar measure when the subgroup has open centre. -/
theorem kpTrace_compatible_of_open_center (Λ : Subgroup G) (hΛ : IsClosed (Λ : Set G))
    (hc : (Subgroup.center Λ : Set Λ) ∈ 𝓝 1) [MeasurableSpace Λ] [BorelSpace Λ]
    [MeasurableSpace (LeftQuotient Λ)] [BorelSpace (LeftQuotient Λ)]
    (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (ν : Measure (LeftQuotient Λ)) [IsFiniteMeasure ν] (hn : ν ≠ 0)
    (hi : ∀ g, MeasurePreserving (QuotientIntegration.rightTranslate Λ g) ν ν) :
    ∃ vol : Measure Λ, vol.IsHaarMeasure ∧ ∃ _ : vol.IsMulRightInvariant, IsCompatible Λ dg vol ν := by
  let := leftQuotient_t2Space Λ hΛ
  let := leftQuotient_locallyCompactSpace Λ
  let := (leftQuotient_isOpenQuotientMap Λ).secondCountableTopology
  let : SecondCountableTopology Λ := TopologicalSpace.Subtype.secondCountableTopology (Λ : Set G)
  let : LocallyCompactSpace Λ := hΛ.locallyCompactSpace
  let m := (Measure.haar : Measure Λ)
  let := rightInvariant_open_center hc m
  obtain ⟨nu0, hnu0⟩ := compatibleMeasureExists Λ hΛ dg m
  let := hnu0.regular
  obtain ⟨c, hc', he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient Λ hΛ m
    ν nu0 hn hnu0.nonzero hi hnu0.right_invariant
  let b := c.toNNReal
  have hb : b ≠ 0 := (Real.toNNReal_pos.mpr hc').ne'
  have he' : ν = b • nu0 := he
  have hav (f : G → ℂ) : quotientAverage Λ (b⁻¹ • m) f = b⁻¹ • quotientAverage Λ m f := by
    funext y
    obtain ⟨x, rfl⟩ := LeftCosetSpace.mk_surjective Λ y
    exact integral_smul_nnreal_measure _ _
  refine ⟨b⁻¹ • m, IsHaarMeasure.nnreal_smul m (inv_ne_zero hb), inferInstance,
    hn, inferInstance, hi, ?_, ?_⟩
  · intro f hf hs
    rw [hav, he']
    exact ((hnu0.averaging_integrable f hf hs).smul (b⁻¹ : ℝ≥0).toReal).smul_measure_nnreal
  · intro f hf hs
    rw [hav, he', integral_smul_nnreal_measure]
    simp only [Pi.smul_apply, NNReal.smul_def, integral_smul, smul_smul, ← NNReal.coe_mul,
      mul_inv_cancel₀ hb, NNReal.coe_one, one_smul, hnu0.integral_formula f hf hs]
end Measures

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

set_option linter.style.haveILetI false

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

open private scalarSection determinantNorm_scalarSection from
  Langlands.Covering.KazhdanPatterson.KPSplitCentreQuotientGeometry
open AdelicBlockDeterminantCharacter AdelicGroupPoints
local notation "Δ" => kpAutomorphicSubgroup D σ
local notation "E" => D.cocycle.Extension
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "p" => QuotientGroup.mk' (kpSplitCentreLift D)

include hOpen hπ hσ in
/-- The automorphic subgroup is closed and has open centre. -/
theorem kpTrace_automorphic_topology (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) :
    letI := D.adelicTopology
    IsClosed (Δ : Set E) ∧ (Subgroup.center Δ : Set Δ) ∈ 𝓝 1 := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  letI := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  have hpre : (Γ).comap p = Δ := by
    rw [kpSplitCentreRationalSubgroup, Subgroup.comap_map_eq, QuotientGroup.ker_mk',
      sup_comm, kpAutomorphicSubgroup]
  have hp : Continuous p := (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous
  refine ⟨?_, ?_⟩
  · rw [← hpre]
    exact (Subgroup.isClosed_of_discreteTopology (U := Γ)).preimage hp
  let j : Δ → Γ := fun x => ⟨p x.val, show x.val ∈ (Γ).comap p by rw [hpre]; exact x.property⟩
  have hj : Continuous j := (hp.comp continuous_subtype_val).subtype_mk _
  have hj1 : j 1 = 1 := Subtype.ext (map_one p)
  have hU : j ⁻¹' {1} ∈ 𝓝 1 := (isOpen_discrete _ |>.preimage hj).mem_nhds hj1
  apply mem_of_superset hU
  intro a ha
  have ha' : p a.val = 1 := congrArg Subtype.val (show j a = 1 from ha)
  have haZ : a.val ∈ kpSplitCentreLift D := QuotientGroup.eq_one_iff _ |>.mp ha'
  obtain ⟨s, _, hs, hz⟩ := exists_kpSplitCentreLift_eq_range D hOpen hπ hr hA
  let δ := (determinantNorm K r).toMonoidHom.comp (kpNumberFieldAdelicProjection D)
  have hδ (t) : δ (s t) = t := by
    change determinantNorm K r (kpNumberFieldAdelicProjection D (s t)) = t
    rw [hs, determinantNorm_scalarSection hr]
  apply Subgroup.mem_center_iff.mpr
  intro b
  have h := (kpSplitCentreLift_normal D).conj_mem a.val haZ b.val
  rw [hz] at h haZ
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := haZ
  rw [← hu] at ht
  have he := congrArg δ ht
  rw [hδ, map_mul, map_mul, map_inv, hδ, mul_comm (δ b.val), mul_inv_cancel_right] at he
  subst t
  apply Subtype.ext
  change b.val * a.val = a.val * b.val
  rw [← hu]
  exact (eq_mul_inv_iff_mul_eq.mp ht).symm

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "V" => Lp ℂ 2 ν
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ

/-- The integrated right action before passage to the quotient by split scalars. -/
def kpTraceCoverIntegral (k : E → ℂ) (v : V) : V :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  ∫ g, k g • kpL2RightAction ν hν g v ∂coverHaarMeasure cov

open _root_.CategoryTheory AdelicSubgroupPoints InfiniteAdelicGroupPoints AdelicSiegelFactors RepresentationGrowth
variable
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

include hOpen hπ hσ hν in
/-- A smooth test convolution with pointwise cuspidal image is Hilbert–Schmidt,
including after precomposition by a bounded operator. -/
theorem exists_kpTraceCoverIntegral_hilbertSchmidt (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν] :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∃ (P : StandardParabolicFamily K (kpLinearScheme K r))
      (lifts : CoverStandardRadicalLifts P (kpCoverProjection D) (kpCoverRationalLift D σ)),
      ∀ k : E → ℂ, IsCoverTestFunction (kpCoverProjection D) k → ∀ T : H →L[ℂ] V,
        (∀ u, ∃ v : V, T u = kpTraceCoverIntegral D hOpen hπ σ hν k v ∧
          lifts.IsCuspidalAlong P.top (quotientCoverSmoothing cov Δ k v)) → IsHilbertSchmidt T := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  letI := (cov).t2Space
  letI := (cov).locallyCompactSpace
  letI := (cov).secondCountableTopology
  letI := isHaarMeasure_coverHaarMeasure cov
  letI := adelicHaarUnimodularity.2 K (kpLinearScheme K r) (isConnectedReductive_generalLinear K (Fin r))
  letI := isMulRightInvariant_of_openMap_compact_ker (kpCoverProjection D)
    (cov).isCoveringMap.continuous (cov).isCoveringMap.isOpenMap (cov).finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar
  obtain ⟨hΔ, hcent⟩ := kpTrace_automorphic_topology D hOpen hπ σ hσ hr hA
  letI : LocallyCompactSpace Δ := hΔ.locallyCompactSpace
  letI : SecondCountableTopology Δ := TopologicalSpace.Subtype.secondCountableTopology (Δ : Set E)
  obtain ⟨vol, hvol, hright, hcompat⟩ := kpTrace_compatible_of_open_center Δ hΔ hcent
    (coverHaarMeasure cov) ν hne hν
  let hs := (isConnectedReductive_generalLinear K (Fin r)).smoothDimension_spec
  let hc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hs
  let ρ : MatrixRepresentation (kpLinearScheme K r) (Fin r) := 𝟙 _
  have hN : 0 < r := Nat.pos_of_ne_zero hr
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨P, lifts, hhs⟩ := exists_kpTraceCoverSmoothing (H := H) D hOpen hπ σ hσ hν hs hc ρ hr hA hne hN
  refine ⟨P, lifts, fun k hk T ht => hhs T ?_⟩
  exact hasSmoothCuspidalImage_convolution cov Δ hΔ vol hcompat hs hc ρ P lifts hN
    (kpTrace_automorphic_mass D hOpen hπ σ hσ hr hA ρ hN hρ vol) k hk T ht

end Langlands.KazhdanPatterson
