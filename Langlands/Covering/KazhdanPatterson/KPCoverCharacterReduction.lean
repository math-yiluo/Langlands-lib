import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.KPCoverRegularValues
import Langlands.Covering.KazhdanPatterson.KPCoverDensityRecovery
import Langlands.BaseChange.CompactCharacterBound.DiscriminantComparison
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.HarmonicAnalysis.Distribution.LocalValuesDensity

/-! # Character functions on locally split covers of the general linear group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange HarmonicAnalysis JacquetLanglands MeasureTheory Measure Set Function
  UnitConjugation _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
attribute [local instance] trivialCoefficientAction

/-- Weighted Fourier bounds on semisimple algebras for the subgroups arising in descent. -/
def HasSemisimpleSubgroupFourierBounds (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] : Prop :=
  ∀ (A : Type) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    haveI := IsModuleTopology.isTopologicalRing F A
    ∀ Γ : Subgroup Aˣ, IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
      HasSubgroupFourierBound F A Γ

universe w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection σ))

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coverSemisimpleCharacterRecovery (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ σ.Extension V)
    (hπ : IsAdmissible π), π.IsIrreducible → ∀ s : σ.Extension,
    Module.End.IsSemisimple (unitConjugationAlgEquiv (F := F) (projection σ s)).toLinearMap →
    ∃ U : Set σ.Extension, IsOpen U ∧ s ∈ U ∧ (∃ θ, IsCharacterDensityOn π hπ θ U) ∧
      (HasSemisimpleSubgroupFourierBounds F → ∃ C : ℝ, ∀ z ∈ U, ∀ c : ℂ,
        HasCharacterValue π hπ z c → kpWeylDiscriminantFactor (projection σ z) * ‖c‖ ≤ C) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  intro V _ _ π hπ hirr s hs
  let Mat := Matrix (Fin r) (Fin r) F
  let G := GeneralLinear r F
  let : SecondCountableTopology F := LocalFieldTopology.secondCountableTopology F
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  let : SecondCountableTopology Mat :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → F))
  let : MeasurableSpace Mat := borel Mat
  let : BorelSpace Mat := ⟨rfl⟩
  let : CompactOpenExhaustion Mat := compactOpenExhaustion_of_finiteDimensional F Mat
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  let ν : Measure σ.Extension := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs (Measure.haar : Measure σ.Extension).IsHaarMeasure
  let : ν.IsMulRightInvariant :=
    Haar.isMulRightInvariant_of_modularCharacter_eq_one (kpCover_modularCharacter σ D hn) ν
  obtain ⟨L⟩ := exists_coverExponentialChart (F := F) σ D hn hA
  let α := unitConjugationAlgEquiv (F := F) (projection σ s)
  let S := adjointFixedAlgebra α
  obtain ⟨V₀, hV₀, C₃, hC₃⟩ := weylDiscriminantExpComparison F r (projection σ s) α (fun _ => rfl) hs
  obtain ⟨U, hU, hsU, ⟨η, hη, htr⟩, hB⟩ :=
    coverDensityRecovery (F := F) (s := s) L ν π hπ hirr hs V₀ hV₀
  refine ⟨U, hU, hsU, ⟨η, isCharacterDensityOn_of_oneHaar ν (hη.locallyIntegrable.locallyIntegrableOn U)
    (fun f hf => ?_)⟩, fun h => ?_⟩
  · rw [htr f hf]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : IsModuleTopology F S := isModuleTopologyOfFiniteDimensional
  let : IsSemisimpleRing S := isSemisimpleRing_adjointFixedAlgebra α hs
  let Γ := MonoidHom.ker (fixedUnitCommutatorCharacter (F := F) σ s)
  obtain ⟨Cb, hCb⟩ := hB (h S Γ (isOpen_fixedUnitCommutatorCharacter_ker σ s D)
    (Subgroup.finiteIndex_ker _) (Abelianization.commutator_subset_ker _))
  refine ⟨Real.sqrt (max C₃ 0) * Cb, fun z hz c hc => ?_⟩
  obtain ⟨Z, hZV, a, g, hg, hZ, hb⟩ := hCb z hz
  have hD : LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant (projection σ z)) ≤
      max C₃ 0 * LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z) := by
    rw [hg, weylDiscriminant_conj]
    exact (hC₃ Z hZV g hZ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [kpWeylDiscriminantFactor, mul_comm _ ‖c‖]
  calc
    _ ≤ ‖c‖ * Real.sqrt (max C₃ 0 * LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hD) (norm_nonneg _)
    _ = Real.sqrt (max C₃ 0) *
          (‖c‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (adjointEta F Z))) := by
      rw [Real.sqrt_mul (le_max_right _ _)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb c (hc ν)) (Real.sqrt_nonneg _)

/-- A common character function with regular values. Only the additional weighted
bound requires the subgroup Fourier estimate. -/
def HasCoverCharacterFunction : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_t2Space F r
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  haveI := D.t2Space
  haveI := D.locallyCompactSpace
  haveI := D.totallyDisconnectedSpace
  ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ σ.Extension V)
    (hπ : IsAdmissible π), π.IsIrreducible →
    ∃ Θ : σ.Extension → ℂ, IsCharacterFunction π hπ Θ ∧
      (∀ z : σ.Extension, IsRegularSemisimple (projection σ z) → HasCharacterValue π hπ z (Θ z)) ∧
      (HasSemisimpleSubgroupFourierBounds F → ∀ x : σ.Extension, ∃ U ∈ 𝓝 x,
        ∃ C : ℝ, ∀ z ∈ U, IsRegularSemisimple (projection σ z) →
          kpWeylDiscriminantFactor (projection σ z) * ‖Θ z‖ ≤ C)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem coverCharacterFunction (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) :
    HasCoverCharacterFunction.{w} σ D := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  have := LocalFieldTopology.t2Space F
  intro V _ _ π hπ hirr
  let S : Set σ.Extension := {y | Module.End.IsSemisimple
    (unitConjugationAlgEquiv (F := F) (projection σ y)).toLinearMap}
  have hclosure (x : σ.Extension) :
      ∃ y ∈ closure (range fun a : σ.Extension => a * x * a⁻¹), y ∈ S :=
    exists_semisimple_mem_cover_conjugacyClosure σ D hn x
  have hlocal := coverSemisimpleCharacterRecovery σ D hn hA π hπ hirr
  obtain ⟨Ξ, hΞ, _⟩ := exists_characterFunction_of_conjugacyClosure (ρ := π) (hρ := hπ)
    S ∅ (by simp) hclosure (by
      intro s hs
      obtain ⟨U, hU, hsU, ⟨θ, hθ⟩, _⟩ := hlocal s hs
      exact ⟨U, hU, hsU, θ, hθ, by simp⟩)
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  let J := {μ : Measure σ.Extension // μ.IsHaarMeasure}
  let T (μ : J) : Distribution σ.Extension :=
    have := μ.property
    Character.distribution μ.val π hπ
  let R : Set σ.Extension := {z | IsRegularSemisimple (projection σ z)}
  have hRo : IsOpen R := (isOpen_regularSemisimple r).preimage D.continuous_projection
  obtain ⟨Θ, hΘ, hreg⟩ := Distribution.regularValuesDensity (fun μ : J => μ.val) T R
    ⟨⟨Measure.haar, inferInstance⟩⟩ (fun μ => by
      have := μ.property
      infer_instance) (fun μ => by
      have := μ.property
      infer_instance) hRo ⟨Ξ, fun μ => by
      have := μ.property
      exact hΞ μ.val⟩ (fun x hx => by
      obtain ⟨c, hc⟩ := coverRegularValues σ D hn hA π hπ hirr x hx
      exact ⟨c, fun μ => by
        have := μ.property
        exact hc μ.val⟩)
  have hχ : IsCharacterFunction π hπ Θ := fun μ hμ => hΘ ⟨μ, hμ⟩
  have hval (z : σ.Extension) (hz : z ∈ R) : HasCharacterValue π hπ z (Θ z) :=
    hχ.hasCharacterValue (hreg z hz)
  refine ⟨Θ, hχ, hval, fun hB x => ?_⟩
  obtain ⟨y, hy, hyS⟩ := hclosure x
  obtain ⟨U, hU, hyU, _, hb⟩ := hlocal y hyS
  obtain ⟨C, hC⟩ := hb hB
  obtain ⟨_, hzU, a, rfl⟩ := mem_closure_iff.mp hy U hU hyU
  let e := Distribution.conjugationHomeomorph a
  refine ⟨e ⁻¹' U, (hU.preimage e.continuous).mem_nhds hzU, C, fun z hz hregz => ?_⟩
  have hval' : HasCharacterValue π hπ (e z) (Θ z) := by
    simpa only [e, Distribution.conjugationHomeomorph_apply, inv_inv] using
      (hval z hregz).conjugate a⁻¹
  simpa only [kpWeylDiscriminantFactor, e, Distribution.conjugationHomeomorph_apply, map_mul,
    map_inv, weylDiscriminant_conj] using hC (e z) hz _ hval'

/-- The subgroup estimate suffices for the weighted clause of the KP character theorem. -/
theorem kpCharacterLocalIntegrability_of_subgroupFourierBounds
    (h : ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [CharZero K], HasSemisimpleSubgroupFourierBounds K) :
    KPCharacterLocalIntegrabilityStatement := by
  intro K _ _ _ _ _ m _ hζ hm hA H _ d _ c hc ψ _ G E W _ _ π hπ hirr
  obtain ⟨Θ, hΘ, hval, hbound⟩ := coverCharacterFunction G E hm hA π hπ hirr
  exact ⟨Θ, hΘ, hval, hbound (h K)⟩

end Langlands.KazhdanPatterson
