import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.TwoBlockLeftQuotientVanishing
import Langlands.TraceFormula.TwistedOrbitalConjugation

/-! # Vanishing of determinant-weighted orbital integrals off the elliptic set -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- A measurable test with vanishing two-sided constant terms has zero
determinant-weighted orbital integral at a regular nonelliptic element.
The determinant character is constant along each unipotent integration. -/
theorem kappaOrbitalIntegral_eq_zero_of_not_regularElliptic (hn : 0 < n)
    (κ : Fˣ →* Circle) (hκ : Continuous κ) (γ : GeneralLinear n F)
    (hreg : IsRegularSemisimple γ) (hell : ¬ IsRegularElliptic γ) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
      (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (glCentralizer γ))),
      IsCompatible (glCentralizer γ) μG μT ν →
      ∀ (f : GeneralLinear n F → ℂ), Measurable f →
      (∀ (B : BlockShape n), B.length = 2 →
        ∀ (μU : Measure (B.unipotentSubgroup F)), μU.IsHaarMeasure →
          ∀ x y : GeneralLinear n F, ∫ u : B.unipotentSubgroup F, f (x * u.val * y) ∂μU = 0) →
      kappaOrbitalIntegral κ γ ν f = 0 := by
  intro μG _ μT _ _ ν hν f hf hct
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let G := GeneralLinear n F
  let ω := κ.comp (determinant (n := n) (R := F))
  have hω : Continuous ω := hκ.comp (determinantContinuous (R := F) (n := n)).continuous
  by_cases hT : ∀ t ∈ glCentralizer γ, ω t = 1
  · rw [kappaOrbitalIntegral, dite_eq_left hT]
    have := LocalFieldTopology.t2Space F
    have := LocalFieldTopology.generalLinear_t2Space F n
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    have := LocalFieldTopology.generalLinear_secondCountableTopology F n
    have : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
    have := generalLinear_haar_rightInvariant F n μG
    obtain ⟨K, hK, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n Set.univ Filter.univ_mem
    obtain ⟨k, hk, hkn, g, m, hg, -, -, hm⟩ :=
      exists_twoBlock_of_regularSemisimple_of_not_regularElliptic hn γ hreg hell
    let B := ProductLeviChamber.twoBlock n k hk hkn
    let θ := MonoidHom.id G
    let δ := twistedConj θ g γ
    have hδ : δ = B.leviEmbedding F m := hg
    let μT' := Measure.map (TraceFormula.twistedCentralizerConj θ g γ) μT
    let ν' := Measure.map (TraceFormula.twistedQuotientConj θ g γ) ν
    have : μT'.IsMulRightInvariant :=
      isMulRightInvariant_map_continuousMulEquiv (TraceFormula.twistedCentralizerConj θ g γ) μT
    have : μT'.IsHaarMeasure := (TraceFormula.twistedCentralizerConj θ g γ).isHaarMeasure_map μT
    have hν' : IsCompatible (glCentralizer δ) μG μT' ν' :=
      TraceFormula.isCompatible_twistedQuotientConj θ g γ μT μG ν hν
    have hT' : ∀ t ∈ glCentralizer δ, ω t = 1 := by
      intro t ht
      have h := hT _ ((TraceFormula.twistedCentralizerConj θ g γ).symm ⟨t, ht⟩).property
      change ω (g * t * g⁻¹) = 1 at h
      simpa [map_mul, mul_left_comm, mul_comm, mul_assoc] using h
    let a := weightedOrbitFunction ω δ hT' f
    have hz : (∫ q, a q ∂ν') = 0 := by
      by_cases hInt : Integrable a ν'
      · have hb : ∀ (s : G) (μs : Measure (glCentralizer s)) [μs.IsHaarMeasure]
            [μs.IsMulRightInvariant] (νs : Measure (LeftQuotient (glCentralizer s))),
            IsCompatible (glCentralizer s) μG μs νs →
            ∀ hs : (∀ t ∈ glCentralizer s, ω t = 1),
              Integrable (weightedOrbitFunction ω s hs f) νs →
                s = B.leviEmbedding F m → weightedOrbitalIntegral ω s hs νs f = 0 := by
          intro s μs _ _ νs hνs hs hInts heq
          subst s
          refine integral_leftQuotient_eq_zero_of_integrable_twoBlock K hK
            (B := B) rfl m hm μG μs νs hνs (weightedOrbitFunction ω _ hs f) ?_ hInts ?_
          · change Measurable (fun x : G => (ω x : ℂ) * f (x⁻¹ * (B.leviEmbedding F m) * x))
            exact (continuous_subtype_val.comp hω).measurable.mul
              (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id).measurable)
          · intro μU hμU x
            have := hμU
            have hU (u : B.unipotentSubgroup F) : ω u.val = 1 := by
              change κ (determinant u.val) = 1
              rw [B.determinant_eq_one_of_mem_unipotentSubgroup u.property, map_one]
            have hu (u : B.unipotentSubgroup F) :
                weightedOrbitFunction ω (B.leviEmbedding F m) hs f
                    (leftQuotientMap _ (u.val * x)) =
                  (ω x : ℂ) * f (x⁻¹ * (u.val⁻¹ * B.leviEmbedding F m * u.val) * x) := by
              simp only [leftQuotientMap_apply, weightedOrbitFunction_mk, map_mul, hU,
                one_mul, mul_inv_rev, mul_assoc]
            refine (integral_congr_ae (Filter.Eventually.of_forall hu)).trans ?_
            rw [integral_const_mul, integral_unipotent_conj_eq_zero rfl m hm μU (hct B rfl) x,
              mul_zero]
        exact hb δ μT' ν' hν' hT' hInt hδ
      · exact integral_undef hInt
    let e := (TraceFormula.twistedQuotientConj θ g γ).toMeasurableEquiv
    have he (q : LeftQuotient (glCentralizer γ)) :
        a (e q) = ((ω g : ℂ)⁻¹) * weightedOrbitFunction ω γ hT f q := by
      induction q using Quotient.inductionOn with
      | h x =>
        change weightedOrbitFunction ω δ hT' f (TraceFormula.twistedQuotientConj θ g γ (Quotient.mk _ x)) =
          _
        have hconj : (g⁻¹ * x)⁻¹ * δ * (g⁻¹ * x) = x⁻¹ * γ * x := by
          change twistedConj θ (g⁻¹ * x) (twistedConj θ g γ) = twistedConj θ x γ
          rw [twistedConj_mul, mul_inv_cancel_left]
        rw [twistedQuotientConj_mk, weightedOrbitFunction_mk, weightedOrbitFunction_mk,
          hconj, map_mul, map_inv, Circle.coe_mul, Circle.coe_inv, mul_assoc]
    change (∫ q, a q ∂Measure.map e ν) = 0 at hz
    rw [integral_map_equiv e] at hz
    change (∫ q, a (e q) ∂ν) = 0 at hz
    simp only [he, integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Circle.coe_ne_zero (ω g)))
  · exact dite_eq_right hT

end Langlands.BaseChange
