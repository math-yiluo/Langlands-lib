import Langlands.Covering.KazhdanPatterson.KPCoverDescendedDensity
import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentCutoff
import Langlands.BaseChange.SubgroupCharacter.SubgroupSemisimpleDensityRecovery
import Langlands.BaseChange.CompactCharacterBound.PointwiseDescent

/-! # Character density in a neighborhood of a semisimple lift -/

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

/-- Recovery of the density on the cover and of a weighted estimate for local
values, the latter conditional on a Fourier bound for the fixed-unit kernel. -/
def HasCoverDensityRecovery (D : LocalSplitData (projection κ)) : Prop :=
  letI : MeasurableSpace S := borel S
  letI : BorelSpace S := ⟨rfl⟩
  letI : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI : MeasurableSpace G := borel G
  letI : BorelSpace G := ⟨rfl⟩
  ∀ [SecondCountableTopology G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {W : Type uW} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (hπ : IsAdmissible π),
    π.IsIrreducible → Module.End.IsSemisimple (α).toLinearMap →
    ∀ V₀ ∈ 𝓝 (0 : S), ∃ U : Set G, IsOpen U ∧ s ∈ U ∧
      (∃ η : G → ℂ, Integrable η ν ∧ ∀ f : SchwartzBruhat G,
        support (f : G → ℂ) ⊆ U → Character.distribution ν π hπ f = ∫ x, η x * f x ∂ν) ∧
      (HasSubgroupFourierBound F S Γ → ∃ Cb : ℝ, ∀ z ∈ U, ∃ Z ∈ V₀, ∃ a g : Aˣ,
        projection κ z = a * g * a⁻¹ ∧ g.val = (NormedSpace.exp Z : S).val * (projection κ s).val ∧
        ∀ c : ℂ, HasLocalValue ν (Character.distribution ν π hπ) z c →
          ‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)) ≤ Cb)

variable [Finite C₀] [IsSemisimpleRing A] [IsUltrametricDist A] [ProperSpace A]
  [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A] [BorelSpace A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coverDensityRecovery (L : CoverExponentialChart κ D) :
    HasCoverDensityRecovery.{u, v, uW} (F := F) (s := s) D := by
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro hcount _ _ ν _ _ W _ _ π hπ hirr hs V₀ hV₀
  let : ProperSpace S := FiniteDimensional.proper F S
  let ρ : AdditiveHaarMeasure S := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let : ρ.measure.IsAddHaarMeasure := ρ.isAddHaar
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨B⟩ := exists_coverSemisimpleSlice (F := F) κ D s L hs
  let Δ := Character.distribution ν π hπ
  obtain ⟨P, T, C, hC, hCB, h₀, hP, hT, hInv⟩ :=
    coverSemisimpleDescentCutoff B hcount ρ.measure hs ν Δ (distribution_isConjugationInvariant ν π hπ)
  let T₀ := Distribution.clopenCutoff hC hCB T
  have hAgree := (Distribution.clopenCutoff_spec hC hCB T).2.1 B.isOpen_domain
  have hΓo : IsOpen (Γ : Set Sˣ) := isOpen_fixedUnitCommutatorCharacter_ker κ s D
  have hΓi : (Γ).FiniteIndex := Subgroup.finiteIndex_ker _
  have hΓc : commutator Sˣ ≤ Γ := Abelianization.commutator_subset_ker _
  obtain ⟨Y, hY, hY₀, hYC, ⟨θ, hθ, hTY⟩, hBnd⟩ :=
    B.descendedDensity ρ ν π hπ P T Γ T₀ C (coverSmallLiftConjugation (F := F) L) hs hirr
      hP hT hΓo hΓi hΓc hC h₀ hCB hInv hAgree V₀ hV₀
  let : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let : LocallyCompactSpace B.domain := B.isOpen_domain.locallyCompactSpace
  let ξ := ρ.measure.comap (Subtype.val : B.domain → S)
  let : IsFiniteMeasureOnCompacts ξ := IsFiniteMeasureOnCompacts.comap' ρ.measure
    continuous_subtype_val B.isOpen_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  let : ξ.IsOpenPosMeasure := IsOpenPosMeasure.comap ρ.measure B.isOpen_domain.isOpenEmbedding_subtypeVal
  let y₀ : B.domain := ⟨0, B.zero_mem⟩
  obtain ⟨V, hV, hy₀V, θ', hθ', hT'⟩ := openSubsetLocalDensity B.isOpen_domain hC.isOpen hY
    h₀ hY₀ ρ.measure T₀ T θ hθ hTY hAgree y₀.property
  have hq := B.continuous_conjugation
  have he : B.conjugation (1, y₀) = s := by
    simp only [CoverSemisimpleSlice.conjugation, y₀, B.lift_zero, one_mul, inv_one, mul_one]
  obtain ⟨U, hU, hsU, η, hη, hident⟩ := pushforwardLocalDensity (P := P) Δ
    (univ ×ˢ V) (1, y₀) hq hP (isOpen_univ.prod hV) ⟨trivial, hy₀V⟩
    ⟨θ' ∘ Prod.snd, (locallyIntegrableOn_univ.2
        (locallyIntegrable_comp_snd_prod_of_integrable ν ξ θ' hθ')).mono_set (subset_univ _),
      fun f hf => by
        change (Δ.comp P) f = _
        rw [hT]
        exact tensor_ofMeasure_apply_of_localDensity ν ξ θ' hθ' T hT' f hf⟩
  let O : Set (G × B.domain) := univ ×ˢ (Subtype.val ⁻¹' Y)
  have hO : IsOpen O := isOpen_univ.prod (hY.preimage continuous_subtype_val)
  have hN := image_mem_nhds_of_isTestPushforward hP hq hO
    (show (1, y₀) ∈ O from ⟨trivial, hY₀⟩)
  rw [he] at hN hsU
  obtain ⟨N, hNsub, hNo, hsN⟩ := mem_nhds_iff.mp hN
  refine ⟨U ∩ N, hU.inter hNo, ⟨hsU, hsN⟩,
    ⟨η, hη, fun f hf => hident f (hf.trans inter_subset_left)⟩, fun hL => ?_⟩
  obtain ⟨Cb, hCb⟩ := hBnd hL
  refine ⟨Cb, fun z hz => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hNsub hz.2
  obtain ⟨Z, hZ, hExp, hVal⟩ := hCb p.2.val hp.2
  refine ⟨Z, hZ, projection κ (p.1 * s), projection κ (B.lift p.2) * projection κ s, ?_, ?_, ?_⟩
  · simp only [CoverSemisimpleSlice.conjugation, map_mul, map_inv]
    group
  · rw [Units.val_mul, B.projects, sub_eq_iff_eq_add'.mp hExp]
    rfl
  · intro c hc
    exact hVal c (hasLocalValue_of_extendZero B.isOpen_domain hC.isOpen hAgree (hYC hp.2)
      (hasLocalValue_of_tensor hq hP hT hc))

end Langlands.KazhdanPatterson
