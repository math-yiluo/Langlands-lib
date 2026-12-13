import Langlands.Covering.KazhdanPatterson.KPCoverExponentialCutoff
import Langlands.BaseChange.CompactCharacterBound.DescendedFourierBound
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCharacteristicConicFinitenessProof
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupFourierRegularityProof

/-! # Local density and transfer of a weighted estimate to the lifted slice -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

open BaseChange.CompactCharacterBound
open Hecke.TestFunction (pullback)
open scoped _root_.Topology

/-- Weighted Fourier estimate for distributions invariant under a subgroup of units
and supported in the closure of the unit conjugates of a compact set. -/
def HasSubgroupFourierBound (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]
    (Γ : Subgroup Aˣ) : Prop :=
  haveI := IsModuleTopology.isTopologicalRing F A
  ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
    (μ : AdditiveHaarMeasure A) (ω : Set A), IsCompact ω →
    ∀ T ∈ subgroupInvariantSupportedIn Γ ω,
      ∃ Θ : A → ℂ, (∀ f : SchwartzBruhat A,
        distributionFourier ψ hB.isSymm hB.nondegenerate μ T f = ∫ X, Θ X * f X ∂μ.measure) ∧
        ∀ K : Set A, IsCompact K → ∃ C : ℝ, ∀ X ∈ K,
          ‖Θ X‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F X)) ≤ C

attribute [local instance] trivialCoefficientAction

variable {F : Type u} {C₀ : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup C₀] [CharZero F]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : CompleteSpace F := LocalGalois.localNormedField_complete F
private local instance : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {A : Type v} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
  {κ : CentralTwoCocycle Aˣ C₀} {D : LocalSplitData (projection κ)} {s : κ.Extension}
  (B₀ : CoverSemisimpleSlice (F := F) κ D s)

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension

namespace CoverSemisimpleSlice

variable [IsUltrametricDist A]
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

variable [ProperSpace A] [SecondCountableTopology A] [CompactOpenExhaustion A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]


/-- A density near zero and, assuming the subgroup Fourier estimate on the fixed
algebra, a bound on all local constant values on the same neighborhood. -/
def HasDescendedDensity [MeasurableSpace S] [BorelSpace S] (ρ : AdditiveHaarMeasure S) : Prop :=
  letI : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π)
    (P : SchwartzBruhat (G × B₀.domain) →ₗ[ℂ] SchwartzBruhat G) (T : Distribution B₀.domain)
    (Γ : Subgroup Sˣ) (T₀ : Distribution S) (C : Set S),
  HasSmallLiftConjugation D →
  Module.End.IsSemisimple (α).toLinearMap →
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.measure.comap (Subtype.val : B₀.domain → S))) ν
    B₀.conjugation P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  IsOpen (Γ : Set Sˣ) → Γ.FiniteIndex → commutator Sˣ ≤ Γ →
  IsClopen C → 0 ∈ C → C ⊆ B₀.domain → IsSubgroupConjugationInvariant Γ T₀ →
  (∀ f : SchwartzBruhat B₀.domain, support (f : B₀.domain → ℂ) ⊆ Subtype.val ⁻¹' C →
    T₀ (SchwartzBruhat.extendZero B₀.isOpen_domain f) = T f) →
  ∀ V₀ ∈ 𝓝 (0 : S), ∃ Y : Set S, IsOpen Y ∧ 0 ∈ Y ∧ Y ⊆ C ∧
    (∃ η : S → ℂ, LocallyIntegrableOn η Y ρ.measure ∧ ∀ f : SchwartzBruhat S,
      support (f : S → ℂ) ⊆ Y → T₀ f = ∫ y, η y * f y ∂ρ.measure) ∧
    (HasSubgroupFourierBound F S Γ → ∃ Cb : ℝ,
      ∀ y ∈ Y, ∃ Z ∈ V₀, NormedSpace.exp Z - 1 = y ∧ ∀ c : ℂ,
        (∃ N : Set S, IsOpen N ∧ y ∈ N ∧ ∀ f : SchwartzBruhat S,
          support (f : S → ℂ) ⊆ N → T₀ f = c * ∫ x, f x ∂ρ.measure) →
        ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)) ≤ Cb)

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem descendedDensity [IsSemisimpleRing A] [MeasurableSpace S] [BorelSpace S] (ρ : AdditiveHaarMeasure S) :
    HasDescendedDensity.{u, v, uW} B₀ ρ := by
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ ν _ _ W _ _ π hπ P T Γ T₀ C hconj hα hirr hP hT hΓo hΓi hΓc hC h₀ hCU hInv hAgree V₀ hV₀
  let : MeasurableSpace (S)ˣ := borel (S)ˣ
  let : BorelSpace (S)ˣ := ⟨rfl⟩
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_finiteDimensional F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hα
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  obtain ⟨Dexp, hDInv, hChart, r₀, hr₀, hChart₀⟩ :=
    B₀.exponentialCutoff Γ C T₀ T hC h₀ hInv hAgree (invariantExponentialDomain F S)
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  obtain ⟨d, hd⟩ := NormedField.exists_one_lt_norm F
  let B := adjointFixedTracePairing α
  have hB : IsInvariantPairing B :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hα,
      adjointFixedTracePairing_conjugation α⟩
  let he := isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate
  have heA := isSelfDualBicharacter_pairingCharacter ψ
    (Langlands.Algebra.regularTraceForm_isSymm F A)
    UnitConjugation.regularTraceForm_nondegenerate_of_isSemisimpleRing
  have hUnit := (localAlgebraCharacteristicHoweData.{u, v} F S).1
  have hFin := localAlgebraSubgroupCharacteristicConicFiniteness F S Γ hΓo hΓi hΓc
  obtain ⟨δ, hδ, hCut⟩ := subgroupCharacteristicHoweRestriction (A := S) Γ d hUnit hFin hd
  let V := characteristicCone (A := S) F δ
  obtain ⟨ε, hε, hVan⟩ := B₀.descendedFourierVanishing ρ.measure ψ ν π hπ P T Γ Dexp
    hconj hα (exponentialStraighteningFromConjugators F A (smallExponentialConjugators F A))
    (exponentialStraighteningFromConjugators F S (smallExponentialConjugators F S)) hirr hP hT
    hΓo hDInv hChart heA he d hd V (isOpen_characteristicCone δ)
    (nilpotentAnnulus_subset_characteristicCone hd hδ)
  have hUo := B₀.isOpen_domain
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (B₀.isOpen_splitDomain.mem_nhds B₀.zero_mem_splitDomain)
  let t := min (r / 2) (min (1 / 2 : ℝ) ε)
  have ht : 0 < t := lt_min (half_pos hr) (lt_min (by norm_num) hε)
  have ht₁ : t < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have htU : closedBall (0 : S) t ⊆ B₀.splitDomain :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))).trans hrU
  let L := (IsUltrametricDist.closedBall_openAddSubgroup S ht).toAddSubgroup
  let L' := he.annihilator (L : Set S)
  have hLo : IsOpen (L : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
  have hLc : IsCompact (L : Set S) := isCompact_closedBall _ _
  have hL'o : IsOpen (L' : Set S) := he.isOpen_annihilator hLc
  have hL'c : IsCompact (L' : Set S) := he.isCompact_annihilator_compactOpen L hLo hLc
  let Df := (bicharacterFourierSB ρ.measure he).dualMap Dexp
  have hPair (k : Sˣ) (x y : S) : pairingCharacter ψ B (conjugationHomeomorph k x)
      (conjugationHomeomorph k y) = pairingCharacter ψ B x y :=
    congrArg (fun z : F => ψ.complex z) (hB.conj_invariant k x y)
  have hDf : IsSubgroupConjugationInvariant Γ Df :=
    subgroupFourierConjugation ρ.measure he Γ Dexp
      (fun u _ => pairingHaarPreservation B ρ.measure hB u) (fun u _ => hPair u) hDInv
  have hLf : ∃ b > 0, ∀ x : S, b < ‖x‖ → x ∉ V →
      Df (latticeCosetTest L' hL'o hL'c x) = 0 := by
    obtain ⟨b, hb, hBnd⟩ := hVan t ht ht₁ ((min_le_right _ _).trans (min_le_right _ _)) htU
    refine ⟨b, hb, fun x hx hxV => hBnd x hx ?_⟩
    rintro ⟨a, ha, hax⟩
    exact hxV ((smul_mem_characteristicCone_iff δ ha x).mp hax)
  obtain ⟨M, hMo, hMc, _, ω, Dsmall, hω, hDsmall, hEq⟩ := hCut L' hL'o hL'c Df hDf hLf
  let J := he.annihilator (M : Set S)
  have hJo : IsOpen (J : Set S) := he.isOpen_annihilator hMc
  have hJM : he.annihilator (J : Set S) = M := compactOpenDoubleAnnihilator he M ρ.measure hMo hMc
  have hFourier : ∀ g : SchwartzBruhat S, (∀ t ∈ he.annihilator (J : Set S),
      ∀ x, g (x + t) = g x) → Df g = Dsmall g := by
    intro g hg
    have hgM : g ∈ latticeInvariantTests M := by
      change ∀ a ∈ M, ∀ x, g (x + a) = g x
      simpa only [hJM] using hg
    change Df g = Dsmall g
    exact congrArg (fun f : Module.Dual ℂ (latticeInvariantTests M) => f ⟨g, hgM⟩) hEq.symm
  obtain ⟨θ₀, hθ₀, hDens₀⟩ := exists_density_on_subgroup_of_subgroupFourierAgreement
    lieAlgebraSubgroupFourierRegularity Γ hΓo hΓi hΓc ψ hB ρ J hω Dexp Dsmall hDsmall hFourier
  have hCo : IsOpen C := hC.isOpen
  obtain ⟨r₁, hr₁, hrB⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem (hJo.mem_nhds J.zero_mem) (hCo.mem_nhds h₀)) hV₀)
  obtain ⟨rE, hrE, hEcong⟩ := exponentialCongruenceHaar (F := F) (A := S)
  let q := min (r₁ / 2) (min (1 / 2 : ℝ) (min r₀ rE))
  have hq : 0 < q := lt_min (half_pos hr₁) (lt_min (by norm_num) (lt_min hr₀ hrE))
  have hq₁ : q < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hqB : closedBall (0 : S) q ⊆ ((J : Set S) ∩ C) ∩ V₀ :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))).trans hrB
  have hqC : closedBall (0 : S) q ⊆ C := fun x hx => (hqB hx).1.2
  have hqU : closedBall (0 : S) q ⊆ B₀.domain := hqC.trans hCU
  have hqJ : closedBall (0 : S) q ⊆ (J : Set S) := fun x hx => (hqB hx).1.1
  have hqV : closedBall (0 : S) q ⊆ V₀ := fun x hx => (hqB hx).2
  have hqr : q ≤ min r₀ rE := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Ξ, hΞ, hHaar⟩ := hEcong q hq hq₁ (hqr.trans (min_le_right _ _))
  let K := normUnitCongruence (R := S) hq.le hq₁
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence hq.le hq₁)
  let b := B₀.normSlice hq hq₁ hqU
  let j : K → S := (Subtype.val : B₀.domain → S) ∘ b
  have hj : IsOpenEmbedding j :=
    hUo.isOpenEmbedding_subtypeVal.comp (B₀.isOpenEmbedding_normSlice hq hq₁ hqU)
  have hMeasure : MeasurePreserving Ξ (ρ.measure.comap (Subtype.val : closedBall (0 : S) q → S))
      (ρ.measure.comap j) := (hHaar ρ.measure).2
  have hBo : IsOpen (closedBall (0 : S) q) := IsUltrametricDist.isOpen_closedBall _ hq.ne'
  have hCompare := hChart₀ q hq hq₁ (hqr.trans (min_le_left _ _)) hqU Ξ hΞ
  have hjB (k : K) : j k ∈ closedBall (0 : S) q := by
    rw [mem_closedBall, dist_zero_right]
    exact k.property
  obtain ⟨η, hη, hηEq⟩ := exponentialDensityTransfer hBo Ξ hj ρ.measure Dexp T₀ hMeasure hCompare
    ⟨θ₀, hθ₀, fun f hf => hDens₀ f (hf.trans hqJ)⟩
  refine ⟨range j, hj.isOpen_range, ⟨1, ?_⟩, ?_,
    ⟨η, hη.locallyIntegrable.locallyIntegrableOn _, hηEq⟩, ?_⟩
  · change (1 : S) - 1 = 0
    exact sub_self _
  · rintro _ ⟨k, rfl⟩
    exact hqC (hjB k)
  intro hL
  obtain ⟨Θ, hrep, hbd⟩ := hL ψ B hB ρ ω hω Dsmall hDsmall
  obtain ⟨c₀, hc₀, hDens⟩ := exists_fourierRestrictionDensity_reflect ρ.measure he J Dexp Dsmall
    hFourier hrep
  let θ := fun x : S => (c₀ : ℂ)⁻¹ * Θ (-x)
  have hθbd (X : Set S) (hX : IsCompact X) : ∃ c : ℝ, ∀ x ∈ X,
      ‖θ x‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F x)) ≤ c := by
    obtain ⟨c, hc⟩ := hbd ((fun x => -x) '' X) (hX.image continuous_neg)
    refine ⟨c₀⁻¹ * c, fun x hx => ?_⟩
    have h := hc (-x) ⟨x, hx, rfl⟩
    rw [residueNormalizedAbsoluteValue_adjointEta_neg] at h
    dsimp only [θ]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hc₀.le)
  let v : closedBall (0 : S) q → S := Subtype.val
  let ι : K → S := v ∘ Ξ.symm
  have hι : IsOpenEmbedding ι := hBo.isOpenEmbedding_subtypeVal.comp Ξ.symm.isOpenEmbedding
  have hComap : ρ.measure.comap ι = ρ.measure.comap j := by
    have hv := hBo.isOpenEmbedding_subtypeVal.measurableEmbedding
    have he := Ξ.symm.toMeasurableEquiv.measurableEmbedding
    change ρ.measure.comap (v ∘ Ξ.symm) = ρ.measure.comap j
    rw [← Measure.comap_comap (f := Ξ.symm) (g := v) (fun _ hs => he.measurableSet_image.mpr hs)
      hv.injective (fun _ hs => hv.measurableSet_image.mpr hs)]
    change (ρ.measure.comap v).comap Ξ.toMeasurableEquiv.symm = ρ.measure.comap j
    rw [Ξ.toMeasurableEquiv.comap_symm]
    exact hMeasure.map_eq
  have hjι (k : K) : NormedSpace.exp (ι k) - 1 = j k := by
    have h := hΞ (Ξ.symm k)
    rw [Ξ.apply_symm_apply] at h
    change NormedSpace.exp ((Ξ.symm k : closedBall (0 : S) q) : S) - 1 = ((k : Sˣ) : S) - 1
    rw [← h]
  have hιB (k : K) : ι k ∈ closedBall (0 : S) q := (Ξ.symm k).property
  obtain ⟨Cb, hCb⟩ := hθbd (closedBall (0 : S) q) (isCompact_closedBall _ _)
  have hw : Continuous fun Z : S =>
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)) :=
    Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
      (continuous_adjointEta F S))
  refine ⟨Cb, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨ι k, hqV (hιB k), hjι k, ?_⟩
  rintro c ⟨N, hN, hkN, hT₀N⟩
  let N' := ι '' (j ⁻¹' N)
  have hN' : IsOpen N' := hι.isOpenMap _ (hN.preimage hj.continuous)
  have hιC : IsCompact (range ι) := isCompact_range hι.continuous
  refine norm_mul_le_of_integral_eq_const_mul ρ.measure hw (fun _ => Real.sqrt_nonneg _) hN'
    (θ := θ) (C := Cb) ?_ ?_ ⟨k, hkN, rfl⟩
  · rintro _ ⟨k', -, rfl⟩
    exact hCb _ (hιB k')
  intro f hf
  have hfι : support (f : S → ℂ) ⊆ range ι := hf.trans (image_subset_range _ _)
  have hfJ : support (f : S → ℂ) ⊆ (J : Set S) := by
    rintro x hx
    obtain ⟨k', rfl⟩ := hfι hx
    exact hqJ (hιB k')
  rw [← hDens f hfJ]
  let g := pullback hι.isEmbedding.toHomeomorph (SchwartzBruhat.restrictClosed hιC.isClosed f)
  have hg : openEmbeddingTestExtension hι g = f := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ range ι
    · obtain ⟨k', rfl⟩ := hy
      rw [openEmbeddingTestExtension_apply]
      rfl
    · rw [openEmbeddingTestExtension_apply_of_not_mem hι g hy]
      exact (notMem_support.mp (fun h => hy (hfι h))).symm
  have hgk (k' : K) : g k' = f (ι k') := rfl
  have hgN : support (openEmbeddingTestExtension hj g : S → ℂ) ⊆ N := by
    intro y hy
    by_cases hyr : y ∈ range j
    · obtain ⟨k', rfl⟩ := hyr
      have hy' : openEmbeddingTestExtension hj g (j k') ≠ 0 := hy
      rw [openEmbeddingTestExtension_apply, hgk] at hy'
      obtain ⟨k'', hk'', hk''eq⟩ := hf hy'
      rw [← hι.injective hk''eq]
      exact hk''
    · exact absurd (openEmbeddingTestExtension_apply_of_not_mem hj g hyr) hy
  rw [← hg, hCompare g, hT₀N _ hgN, integral_openEmbeddingTestExtension hj,
    integral_openEmbeddingTestExtension hι, hComap]

end CoverSemisimpleSlice
end Langlands.KazhdanPatterson
