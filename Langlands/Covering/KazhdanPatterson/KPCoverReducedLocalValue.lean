import Langlands.Covering.KazhdanPatterson.KPCoverLocalValueTransfer

/-! # Local values at lifts with reduced fixed algebra -/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u v uW

open BaseChange MeasureTheory Measure HarmonicAnalysis UnitConjugation Character Set Function
  Metric _root_.Topology
open NormalizedTwoCocycle.Extension (projection)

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

open BaseChange.CompactCharacterBound JacquetLanglands
open scoped _root_.Topology

local notation "α" => unitConjugationAlgEquiv (F := F) (projection κ s)
local notation "S" => adjointFixedAlgebra α
local notation "G" => κ.Extension
local notation "Γ" => MonoidHom.ker (fixedUnitCommutatorCharacter (F := F) κ s)

/-- The character has a local value when the semisimple conjugation operator
has a fixed algebra without nonzero nilpotents. -/
def HasCoverReducedLocalValue (D : LocalSplitData (projection κ)) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π),
    π.IsIrreducible → Module.End.IsSemisimple (α).toLinearMap →
    (∀ x : S, IsNilpotent x → x = 0) →
    ∃ c : ℂ, HasLocalValue ν (Character.distribution ν π hπ) s c

variable [IsSemisimpleRing A] [IsUltrametricDist A] [ProperSpace A]
  [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coverReducedLocalValue (L : CoverExponentialChart κ D) :
    HasCoverReducedLocalValue.{u, v, uW} (F := F) (s := s) D := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro hcount _ _ ν _ _ W _ _ π hπ hirr hs hRed
  let : ProperSpace S := FiniteDimensional.proper F S
  let ρ : AdditiveHaarMeasure S := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨B₀⟩ := exists_coverSemisimpleSlice (F := F) κ D s L hs
  let Δ := Character.distribution ν π hπ
  obtain ⟨P, T, C, hC, hCB, h₀, hP, hT, hInv⟩ :=
    coverSemisimpleDescentCutoff B₀ hcount ρ.measure hs ν Δ (distribution_isConjugationInvariant ν π hπ)
  let T₀ := Distribution.clopenCutoff hC hCB T
  have hAgree := (Distribution.clopenCutoff_spec hC hCB T).2.1 B₀.isOpen_domain
  have hΓo : IsOpen (Γ : Set Sˣ) := isOpen_fixedUnitCommutatorCharacter_ker κ s D
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
  let : MeasurableSpace (S)ˣ := borel (S)ˣ
  let : BorelSpace (S)ˣ := ⟨rfl⟩
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
  have hconj := coverSmallLiftConjugation (F := F) L
  obtain ⟨Dexp, hDInv, hChart, _⟩ :=
    B₀.exponentialCutoff Γ C T₀ T hC h₀ hInv hAgree (invariantExponentialDomain F S)
  obtain ⟨ψ⟩ := nonempty_unitaryAdditiveCharacter F
  obtain ⟨d, hd⟩ := NormedField.exists_one_lt_norm F
  let B := adjointFixedTracePairing α
  have hB : IsInvariantPairing B :=
    ⟨adjointFixedTracePairing_isSymm α, adjointFixedTracePairing_nondegenerate α hs,
      adjointFixedTracePairing_conjugation α⟩
  let he := isSelfDualBicharacter_pairingCharacter ψ hB.isSymm hB.nondegenerate
  have heA := isSelfDualBicharacter_pairingCharacter ψ
    (Langlands.Algebra.regularTraceForm_isSymm F A)
    UnitConjugation.regularTraceForm_nondegenerate_of_isSemisimpleRing
  have hNil : nilpotentAnnulus d S ⊆ ∅ := by
    rintro x ⟨hx, _, hnil⟩
    rw [hRed x hnil, norm_zero] at hx
    exact False.elim ((one_div_pos.mpr (zero_lt_one.trans hd)).not_ge hx)
  obtain ⟨ε, hε, hVan⟩ := B₀.descendedFourierVanishing ρ.measure ψ ν π hπ P T Γ Dexp
    hconj hs (exponentialStraighteningFromConjugators F A (smallExponentialConjugators F A))
    (exponentialStraighteningFromConjugators F S (smallExponentialConjugators F S)) hirr hP hT
    hΓo hDInv hChart heA he d hd ∅ isOpen_empty hNil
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
  obtain ⟨R, hR, hFar⟩ := hVan t ht ht₁ ((min_le_right _ _).trans (min_le_right _ _)) htU
  obtain ⟨c, N, hN, hN₀, hVal⟩ := hasLocalValue_zero_of_boundedCosetSpectrum ρ.measure he Dexp
    ⟨L', hL'o, hL'c, R, hR, fun x hx => hFar x hx (fun ⟨_, _, h⟩ => h)⟩
  obtain ⟨r₀, hr₀, hChart₀⟩ := hChart
  obtain ⟨r₁, hr₁, hrB⟩ := Metric.mem_nhds_iff.mp ((hN.inter hUo).mem_nhds ⟨hN₀, B₀.zero_mem⟩)
  obtain ⟨rE, hrE, hEcong⟩ := exponentialCongruenceHaar (F := F) (A := S)
  let q := min (r₁ / 2) (min (1 / 2 : ℝ) (min r₀ rE))
  have hq : 0 < q := lt_min (half_pos hr₁) (lt_min (by norm_num) (lt_min hr₀ hrE))
  have hq₁ : q < 1 := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hqB : closedBall (0 : S) q ⊆ N ∩ B₀.domain :=
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr₁))).trans hrB
  have hqU : closedBall (0 : S) q ⊆ B₀.domain := hqB.trans inter_subset_right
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
  let : SecondCountableTopology B₀.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace B₀.domain := B₀.isOpen_domain.locallyCompactSpace
  let ξ := ρ.measure.comap (Subtype.val : B₀.domain → S)
  let : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ρ.measure
    continuous_subtype_val B₀.isOpen_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : ξ.IsOpenPosMeasure := IsOpenPosMeasure.comap ρ.measure B₀.isOpen_domain.isOpenEmbedding_subtypeVal
  let y₀ : B₀.domain := ⟨0, B₀.zero_mem⟩
  have hcb : ξ.comap b = ρ.measure.comap j := by
    have hb := (B₀.isOpenEmbedding_normSlice hq hq₁ hqU).measurableEmbedding
    have hu := hUo.isOpenEmbedding_subtypeVal.measurableEmbedding
    exact Measure.comap_comap (fun _ hs => hb.measurableSet_image.mpr hs) hu.injective
      (fun _ hs => hu.measurableSet_image.mpr hs) ρ.measure
  have hOn : HasLocalValue (ξ.comap b) (T.comp (openEmbeddingTestExtension
      (B₀.isOpenEmbedding_normSlice hq hq₁ hqU))) 1 c := by
    refine ⟨univ, isOpen_univ, trivial, fun g _ => ?_⟩
    have hSupp : support (openEmbeddingTestExtension hι g : S → ℂ) ⊆ N :=
      support_openEmbeddingTestExtension_subset hι g (fun k _ => (hqB (Ξ.symm k).property).1)
    rw [LinearMap.comp_apply, ← hCompare g, hVal _ hSupp, integral_openEmbeddingTestExtension hι,
      hComap, hcb]
  have hY : HasLocalValue ξ T y₀ c := by
    have hOne : b 1 = y₀ := Subtype.ext (show (1 : S) - 1 = 0 from sub_self _)
    rw [← hOne]
    exact hasLocalValue_of_openEmbeddingTestExtension (B₀.isOpenEmbedding_normSlice hq hq₁ hqU)
      isOpen_univ (fun _ _ => rfl) trivial hOn
  have hs₀ : B₀.conjugation (1, y₀) = s := by
    simp only [CoverSemisimpleSlice.conjugation, y₀, B₀.lift_zero, one_mul, inv_one, mul_one]
  have hPull : HasLocalValue (ν.prod ξ) (Δ.comp P) (1, y₀) c := by
    rw [hT]
    exact hasLocalValue_tensor_ofMeasure ν 1 hY
  have h := hasLocalValue_of_testPushforward B₀.continuous_conjugation hP hPull
  rw [hs₀] at h
  exact ⟨c, h⟩

end Langlands.KazhdanPatterson
