import Langlands.Covering.KazhdanPatterson.KPHoweFourierSpan
import Langlands.Covering.KazhdanPatterson.KPUniformFourierVanishing
import Langlands.Covering.KazhdanPatterson.KPCoverDescendedDensity

/-! # A common finite-dimensional space for descended characters -/

noncomputable section
namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

open BaseChange.CompactCharacterBound
open Hecke.TestFunction (pullback)
open scoped _root_.Topology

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

set_option maxHeartbeats 1800000 in
private theorem uniformCutoff (Γ : Subgroup Sˣ) (C : Set S) (hC : IsClopen C) (h₀ : 0 ∈ C)
    (hDomain : InvariantExponentialDomainStatement S) :
    ∃ δ > (0 : ℝ), ∀ (T₀ : Distribution S) (T : Distribution B₀.domain),
      IsSubgroupConjugationInvariant Γ T₀ →
      (∀ f : SchwartzBruhat B₀.domain, support (f : B₀.domain → ℂ) ⊆ Subtype.val ⁻¹' C →
        T₀ (SchwartzBruhat.extendZero B₀.isOpen_domain f) = T f) →
      ∃ D : Distribution S, IsSubgroupConjugationInvariant Γ D ∧
      ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ δ →
      ∀ (htU : closedBall (0 : S) t ⊆ B₀.domain),
        ∀ E : closedBall (0 : S) t ≃ₜ normUnitCongruence (R := S) ht.le ht₁,
          (∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) →
          ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
            (B₀.isOpenEmbedding_normSlice ht ht₁ htU) D T := by
  obtain ⟨Ω, hΩ, hΩ₀, hΩinv, he⟩ := hDomain
  let hU := B₀.isOpen_domain
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp ((hC.2.inter hΩ.2).mem_nhds ⟨h₀, hΩ₀⟩)
  have hδ (t : ℝ) (ht : t ≤ r / 2) : closedBall (0 : S) t ⊆ C ∩ Ω :=
    (closedBall_subset_ball (ht.trans_lt (half_lt_self hr))).trans hrB
  refine ⟨r / 2, half_pos hr, fun T₀ T hInv hAgree => ?_⟩
  let D := exponentialCutoffDistribution hΩ.1 he T₀
  refine ⟨D, exponentialCutoffDistribution_subgroupInvariant (F := F) hΩ.1 _ he T₀ hInv
      (fun u _ x => hΩinv u x), ?_⟩
  intro t ht ht₁ htδ htU E hE
  let M := normUnitCongruence (R := S) ht.le ht₁
  let b := B₀.normSlice ht ht₁ htU
  let hb := B₀.isOpenEmbedding_normSlice ht ht₁ htU
  have hJ : IsOpenEmbedding ((Subtype.val : B₀.domain → S) ∘ b) := hU.isOpenEmbedding_subtypeVal.comp hb
  have hI : IsOpenEmbedding ((Subtype.val : closedBall (0 : S) t → S) ∘ E.symm) :=
    (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne').isOpenEmbedding_subtypeVal.comp
      E.symm.isOpenEmbedding
  have hΩMem (k : M) : (E.symm k).val ∈ Ω := (hδ t htδ (E.symm k).property).2
  have hChart (k : M) : NormedSpace.exp ((E.symm k).val : S) - 1 = (b k).val := by
    have h := hE (E.symm k)
    rw [E.apply_symm_apply] at h
    exact congrArg (fun y : S => y - 1) h.symm
  have hValue (g : SchwartzBruhat M) : D (openEmbeddingTestExtension hI g) =
      T₀ (openEmbeddingTestExtension hJ g) :=
    exponentialCutoffDistribution_chart hΩ.1 he T₀ hI hJ hΩMem hChart g
  intro g
  refine (hValue g).trans ?_
  have hSupport : support (openEmbeddingTestExtension hb g : B₀.domain → ℂ) ⊆
      Subtype.val ⁻¹' C := by
    intro y hy
    have hR : y ∈ range b := by
      by_contra hn
      exact hy (openEmbeddingTestExtension_apply_of_not_mem hb g hn)
    obtain ⟨k, rfl⟩ := hR
    have hk : (b k).val ∈ closedBall (0 : S) t := by
      rw [mem_closedBall, dist_zero_right]
      exact k.property
    exact (hδ t htδ hk).1
  have hTest : openEmbeddingTestExtension hJ g =
      SchwartzBruhat.extendZero hU (openEmbeddingTestExtension hb g) := by
    apply Hecke.TestFunction.ext
    intro y
    by_cases hy : y ∈ range ((Subtype.val : B₀.domain → S) ∘ b)
    · obtain ⟨k, rfl⟩ := hy
      exact (openEmbeddingTestExtension_apply hJ g k).trans (by
        rw [show ((Subtype.val : B₀.domain → S) ∘ b) k = (b k).val from rfl,
          SchwartzBruhat.extendZero_apply_subtype, openEmbeddingTestExtension_apply])
    · rw [openEmbeddingTestExtension_apply_of_not_mem hJ g hy]
      by_cases hyU : y ∈ B₀.domain
      · rw [SchwartzBruhat.extendZero_apply_of_mem hU _ hyU]
        symm
        exact openEmbeddingTestExtension_apply_of_not_mem hb g fun ⟨k, hk⟩ =>
          hy ⟨k, congrArg Subtype.val hk⟩
      · exact (SchwartzBruhat.extendZero_apply_of_not_mem hU _ hyU).symm
  rw [hTest, hAgree _ hSupport]

variable [ProperSpace A] [SecondCountableTopology A] [CompactOpenExhaustion A]
  [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]

/-- A common congruence chart and a finite-dimensional space of restrictions
for all the descended distributions with a fixed level and descent domain. -/
def HasDescendedTraceSpan [MeasurableSpace S] [BorelSpace S] (ρ : AdditiveHaarMeasure S) : Prop :=
  letI : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    (U : OpenSubgroup G) (Γ : Subgroup Sˣ) (C : Set S),
  HasSmallLiftConjugation D → Module.End.IsSemisimple (α).toLinearMap →
  IsOpen (Γ : Set Sˣ) → Γ.FiniteIndex → commutator Sˣ ≤ Γ → IsClopen C → 0 ∈ C →
  ∃ (q : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hqU : closedBall (0 : S) q ⊆ B₀.domain)
    (E : Submodule ℂ (Distribution (normUnitCongruence (R := S) hq.le hq₁))),
    FiniteDimensional ℂ E ∧
    ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π)
    (P : SchwartzBruhat (G × B₀.domain) →ₗ[ℂ] SchwartzBruhat G) (T : Distribution B₀.domain)
    (T₀ : Distribution S), π.IsIrreducible → fixedVectors π U.toSubgroup ≠ ⊥ →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.measure.comap (Subtype.val : B₀.domain → S))) ν
    B₀.conjugation P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  IsSubgroupConjugationInvariant Γ T₀ →
  (∀ f : SchwartzBruhat B₀.domain, support (f : B₀.domain → ℂ) ⊆ Subtype.val ⁻¹' C →
    T₀ (SchwartzBruhat.extendZero B₀.isOpen_domain f) = T f) →
  T.comp (openEmbeddingTestExtension (B₀.isOpenEmbedding_normSlice hq hq₁ hqU)) ∈ E

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem descendedTraceSpan [IsSemisimpleRing A] [MeasurableSpace S] [BorelSpace S] (ρ : AdditiveHaarMeasure S) :
    HasDescendedTraceSpan.{u, v, uW} B₀ ρ := by
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ _ ν _ _ U Γ C hconj hα hΓo hΓi hΓc hC h₀
  let : MeasurableSpace (S)ˣ := borel (S)ˣ
  let : BorelSpace (S)ˣ := ⟨rfl⟩
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_finiteDimensional F S
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hα
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  obtain ⟨r₀, hr₀, hChart⟩ := B₀.uniformCutoff Γ C hC h₀ (invariantExponentialDomain F S)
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
  have hFin := localAlgebraSubgroupCharacteristicConicFiniteness F S Γ hΓo hΓi hΓc
  obtain ⟨δ, hδ, hCut⟩ := kpHoweFourierSpan ρ.measure he Γ d hd hFin
  let V := characteristicCone (A := S) F δ
  obtain ⟨ε, hε, hVan⟩ := B₀.uniformFourierVanishing.{u,v,uW} ρ.measure ψ ν U Γ
    hconj hα (exponentialStraighteningFromConjugators F A (smallExponentialConjugators F A))
    (exponentialStraighteningFromConjugators F S (smallExponentialConjugators F S))
    hΓo heA he d hd V (isOpen_characteristicCone δ)
    (nilpotentAnnulus_subset_characteristicCone hd hδ)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (B₀.isOpen_splitDomain.mem_nhds B₀.zero_mem_splitDomain)
  let t := min (r / 2) (min (1 / 2 : ℝ) (min ε r₀))
  have ht : 0 < t := lt_min (half_pos hr) (lt_min (by norm_num) (lt_min hε hr₀))
  have ht₁ : t < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have htU : closedBall (0 : S) t ⊆ B₀.splitDomain :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr))).trans hrU
  let L := (IsUltrametricDist.closedBall_openAddSubgroup S ht).toAddSubgroup
  let L' := he.annihilator (L : Set S)
  have hLo : IsOpen (L : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
  have hLc : IsCompact (L : Set S) := isCompact_closedBall _ _
  have hL'o : IsOpen (L' : Set S) := he.isOpen_annihilator hLc
  have hL'c : IsCompact (L' : Set S) := he.isCompact_annihilator_compactOpen L hLo hLc
  have htε : t ≤ min ε r₀ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨b, hb, hBnd⟩ := hVan t ht ht₁ (htε.trans (min_le_left _ _)) htU
  obtain ⟨J, hJo, _, W, hW, hMem⟩ := hCut L' hL'o hL'c b hb
  obtain ⟨r₁, hr₁, hrJ⟩ := Metric.mem_nhds_iff.mp (hJo.mem_nhds J.zero_mem)
  obtain ⟨rE, hrE, hEcong⟩ := exponentialCongruenceHaar (F := F) (A := S)
  let q := min t (min (r₁ / 2) rE)
  have hq : 0 < q := lt_min ht (lt_min (half_pos hr₁) hrE)
  have hqt : q ≤ t := min_le_left _ _
  have hq₁ : q < 1 := hqt.trans_lt ht₁
  have hqU := (closedBall_subset_closedBall hqt).trans (htU.trans B₀.splitDomain_subset)
  have hqJ : closedBall (0 : S) q ⊆ J :=
    (closedBall_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans_lt
      (half_lt_self hr₁))).trans hrJ
  obtain ⟨Ξ, hΞ, _⟩ := hEcong q hq hq₁ ((min_le_right _ _).trans (min_le_right _ _))
  let M := normUnitCongruence (R := S) hq.le hq₁
  have hI : IsOpenEmbedding ((Subtype.val : closedBall (0 : S) q → S) ∘ Ξ.symm) :=
    (IsUltrametricDist.isOpen_closedBall (0 : S) hq.ne').isOpenEmbedding_subtypeVal.comp
      Ξ.symm.isOpenEmbedding
  have hsupp (g : SchwartzBruhat M) : openEmbeddingTestExtension hI g ∈
      SchwartzBruhat.supportedIn (J : Set S) := by
    intro x hx
    have hx' : x ∈ range ((Subtype.val : closedBall (0 : S) q → S) ∘ Ξ.symm) := by
      by_contra hn
      exact hx (openEmbeddingTestExtension_apply_of_not_mem hI g hn)
    obtain ⟨k, rfl⟩ := hx'
    exact hqJ (Ξ.symm k).property
  let R := (openEmbeddingTestExtension hI).codRestrict _ hsupp
  refine ⟨q, hq, hq₁, hqU, W.map R.dualMap, Module.Finite.map _ _, ?_⟩
  intro X _ _ π hπ P T T₀ hirr hFix hP hT hInv hAgree
  obtain ⟨Dexp, hDInv, hCharts⟩ := hChart T₀ T hInv hAgree
  let Df := (bicharacterFourierSB ρ.measure he).dualMap Dexp
  have hPair (k : Sˣ) (x y : S) : pairingCharacter ψ B (conjugationHomeomorph k x)
      (conjugationHomeomorph k y) = pairingCharacter ψ B x y :=
    congrArg (fun z : F => ψ.complex z) (hB.conj_invariant k x y)
  have hDf : IsSubgroupConjugationInvariant Γ Df :=
    subgroupFourierConjugation ρ.measure he Γ Dexp
      (fun u _ => pairingHaarPreservation B ρ.measure hB u) (fun u _ => hPair u) hDInv
  have hVan' := hBnd π hπ P T Dexp hirr hFix hP hT hDInv
    (hCharts t ht ht₁ (htε.trans (min_le_right _ _)) (htU.trans B₀.splitDomain_subset))
  have hw := hMem Dexp hDf (fun x hx hxV => hVan' x hx (by
    rintro ⟨a, ha, hax⟩
    exact hxV ((smul_mem_characteristicCone_iff δ ha x).mp hax)))
  refine ⟨_, hw, ?_⟩
  apply LinearMap.ext
  exact hCharts q hq hq₁ (hqt.trans (htε.trans (min_le_right _ _))) hqU Ξ hΞ

end CoverSemisimpleSlice
end Langlands.KazhdanPatterson
