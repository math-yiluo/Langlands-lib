import Langlands.BaseChange.CyclicInductionAlgebraMatching
import Langlands.BaseChange.WeightedOrbitalEquiv

/-! # Transport of weighted transfer matching -/

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands Langlands.QuotientIntegration Langlands.TraceFormula
open WeightedOrbitalEquiv

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v u' v'

/-- Pull back a weighted transfer matching along continuous group isomorphisms
that commute with the transfer embeddings and preserve regularity on their
images. The character and transfer factor pull back with the test functions. -/
def CyclicInductionMatchingTransportStatement : Prop :=
  ∀ (F : Type u) (E : Type v) (F' : Type u') (E' : Type v')
    [Field F] [CommRing E] [Field F'] [CommRing E']
    [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace F'] [TopologicalSpace E']
    [IsTopologicalRing F] [IsTopologicalRing E] [IsTopologicalRing F'] [IsTopologicalRing E']
    (m d : ℕ)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    [MeasurableSpace (GeneralLinear (m * d) F')] [BorelSpace (GeneralLinear (m * d) F')]
    [MeasurableSpace (GeneralLinear m E')] [BorelSpace (GeneralLinear m E')]
    (eG : GeneralLinear (m * d) F ≃ₜ* GeneralLinear (m * d) F')
    (eH : GeneralLinear m E ≃ₜ* GeneralLinear m E')
    (ι : GeneralLinear m E →* GeneralLinear (m * d) F)
    (ι' : GeneralLinear m E' →* GeneralLinear (m * d) F'),
    Measurable ι → Measurable ι' →
    (∀ γ, eG (ι γ) = ι' (eH γ)) →
    (∀ γ, IsRegularSemisimple (ι γ) → IsRegularSemisimple (eG (ι γ))) →
    ∀ (ω' : GeneralLinear (m * d) F' →* Circle) (Δ' : GeneralLinear m E' → ℂ)
      (μG : Measure (GeneralLinear (m * d) F)) (μH : Measure (GeneralLinear m E))
      (φ' : GeneralLinear (m * d) F' → ℂ) (f' : GeneralLinear m E' → ℂ),
    AreWeightedTransferMatching ι' ω' Δ' (μG.map eG) (μH.map eH) φ' f' →
    AreWeightedTransferMatching ι (ω'.comp eG.toMonoidHom) (Δ' ∘ eH) μG μH (φ' ∘ eG) (f' ∘ eH)

set_option maxHeartbeats 800000 in
theorem cyclicInductionMatchingTransport : CyclicInductionMatchingTransportStatement.{u, v, u', v'} := by
  intro F E F' E' _ _ _ _ _ _ _ _ _ _ _ _ m d _ _ _ _ _ _ _ _
    eG eH ι ι' hι hι' hComm hReg ω' Δ' μG μH φ' f' hMatch
    γ hγ μTH _ _ μTG _ _ νH νG hνH hνG hCentralizers
  let eTH := centralizerEquiv eH γ
  let eTG := centralizerEquiv eG (ι γ)
  let μTH' := μTH.map eTH
  let μTG' := μTG.map eTG
  let νH' := νH.map (quotientEquiv eH γ)
  let νG' := νG.map (quotientEquiv eG (ι γ))
  let : μTH'.IsHaarMeasure := eTH.isHaarMeasure_map μTH
  let : μTG'.IsHaarMeasure := eTG.isHaarMeasure_map μTG
  let : μTH'.IsMulRightInvariant := isMulRightInvariant_map eTH μTH
  let : μTG'.IsMulRightInvariant := isMulRightInvariant_map eTG μTG
  have hCentralizers' :
      μTH'.map (fun c : twistedCentralizer (MonoidHom.id _) (eH γ) => ι' c.val) =
        μTG'.map (fun c : glCentralizer (eG (ι γ)) => c.val) := by
    have he : Measurable (eG : GeneralLinear (m * d) F → GeneralLinear (m * d) F') :=
      eG.continuous.measurable
    have hIncl : Measurable (fun c : glCentralizer (ι γ) => c.val) := measurable_subtype_coe
    have hEmbed : Measurable (fun c : twistedCentralizer (MonoidHom.id _) γ => ι c.val) :=
      hι.comp measurable_subtype_coe
    have hIncl' : Measurable (fun c : glCentralizer (eG (ι γ)) => c.val) :=
      measurable_subtype_coe
    have hEmbed' :
        Measurable (fun c : twistedCentralizer (MonoidHom.id _) (eH γ) => ι' c.val) :=
      hι'.comp measurable_subtype_coe
    have heTH : Measurable (eTH : twistedCentralizer (MonoidHom.id _) γ →
        twistedCentralizer (MonoidHom.id _) (eH γ)) :=
      eTH.continuous.measurable
    have heTG : Measurable (eTG : glCentralizer (ι γ) → glCentralizer (eG (ι γ))) :=
      eTG.continuous.measurable
    have hmap := congrArg (Measure.map eG) hCentralizers
    rw [Measure.map_map he hEmbed, Measure.map_map he hIncl] at hmap
    change Measure.map _ (Measure.map eTH μTH) = Measure.map _ (Measure.map eTG μTG)
    rw [Measure.map_map hEmbed' heTH, Measure.map_map hIncl' heTG]
    simpa only [eTH, eTG, centralizerEquiv, twistedCentralizerEquiv_apply_coe,
      Function.comp_def, hComm] using hmap
  classical
  -- The lower centralizer and its measure spaces depend on the orbit representative.
  let MatchesAt (δ : GeneralLinear (m * d) F') : Prop :=
    ∀ (ηH : Measure (twistedCentralizer (MonoidHom.id _) (eH γ)))
      [ηH.IsHaarMeasure] [ηH.IsMulRightInvariant]
      (ηG : Measure (glCentralizer δ)) [ηG.IsHaarMeasure] [ηG.IsMulRightInvariant]
      (ξH : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (eH γ))))
      (ξG : Measure (LeftQuotient (glCentralizer δ))),
      IsCompatible (twistedCentralizer (MonoidHom.id _) (eH γ)) (μH.map eH) ηH ξH →
      IsCompatible (glCentralizer δ) (μG.map eG) ηG ξG →
      ηH.map (fun c : twistedCentralizer (MonoidHom.id _) (eH γ) => ι' c.val) =
        ηG.map (fun c : glCentralizer δ => c.val) →
      Δ' (eH γ) * (if h : ∀ c ∈ glCentralizer δ, ω' c = 1 then
          weightedOrbitalIntegral ω' δ h ξG φ' else 0) = orbitalIntegral (eH γ) ξH f'
  have hAtImage : MatchesAt (ι' (eH γ)) :=
    hMatch (eH γ) (hComm γ ▸ hReg γ hγ)
  have hAt : MatchesAt (eG (ι γ)) := (hComm γ).symm ▸ hAtImage
  have hResult := hAt μTH' μTG' νH' νG'
    (isCompatible_map eH γ μH μTH νH hνH)
    (isCompatible_map eG (ι γ) μG μTG νG hνG) hCentralizers'
  have hOrdinary :
      orbitalIntegral (eH γ) νH' f' = orbitalIntegral γ νH (f' ∘ eH) :=
    (integrable_and_twistedOrbitalIntegral_map_equiv eH
      (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γ νH f').2
  have hTrivial :
      (∀ c ∈ glCentralizer (eG (ι γ)), ω' c = 1) ↔
        ∀ c ∈ glCentralizer (ι γ), (ω'.comp eG.toMonoidHom) c = 1 := by
    refine ⟨comp_eq_one_of_mem_centralizer eG (ι γ) ω', ?_⟩
    intro h c hc
    obtain ⟨x, hx⟩ := eTG.surjective ⟨c, hc⟩
    have hx' : eG x.val = c := congrArg (fun y : glCentralizer (eG (ι γ)) => y.val) hx
    rw [← hx']
    exact h x.val x.property
  have hWeighted :
      (if h : ∀ c ∈ glCentralizer (eG (ι γ)), ω' c = 1 then
        weightedOrbitalIntegral ω' (eG (ι γ)) h νG' φ' else 0) =
      (if h : ∀ c ∈ glCentralizer (ι γ), (ω'.comp eG.toMonoidHom) c = 1 then
        weightedOrbitalIntegral (ω'.comp eG.toMonoidHom) (ι γ) h νG (φ' ∘ eG) else 0) := by
    by_cases h : ∀ c ∈ glCentralizer (eG (ι γ)), ω' c = 1
    · rw [dite_eq_left h, dite_eq_left (hTrivial.mp h)]
      exact (integrable_and_weightedOrbitalIntegral_map eG (ι γ) ω' h νG φ').2
    · rw [dite_eq_right h, dite_eq_right (fun h' => h (hTrivial.mpr h'))]
  rw [hWeighted, hOrdinary] at hResult
  exact hResult

end Langlands.BaseChange
