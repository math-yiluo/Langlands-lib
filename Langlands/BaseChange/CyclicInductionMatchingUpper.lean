import Langlands.BaseChange.CyclicInductionFundamentalLemmaUniverse
import Langlands.BaseChange.HoweFactorizationRecurrenceMeasureMatching

/-! # Pointwise matching under an equivalence of inducing fields -/
noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Langlands.BaseChange

open MeasureTheory JacquetLanglands QuotientIntegration TraceFormula Unramified WeightedOrbitalEquiv

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open private restrictionEmbedding_ringEquiv inductionTransferFactor_ringEquiv from
  Langlands.BaseChange.CyclicInductionMatchingRingEquiv

/-- The restriction matrix is unchanged when only the upper field is transported. -/
theorem restrictionEmbedding_upperEquiv {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace L]
    {d m : ℕ} (e : E ≃ₐ[F] L) (he : Continuous e) (he' : Continuous e.symm)
    (b : Module.Basis (Fin d) F E) (γ : GeneralLinear m E) :
    restrictionEmbedding (basisUnderRingEquiv (RingEquiv.refl F) e.toRingEquiv
      (fun a => e.commutes a) b) m (generalLinearRingEquiv e.toRingEquiv he he' γ) =
      restrictionEmbedding b m γ := by
  rw [← restrictionEmbedding_ringEquiv (RingEquiv.refl F) e.toRingEquiv (fun a => e.commutes a)
    continuous_id continuous_id he he']
  exact Matrix.GeneralLinearGroup.ext fun _ _ => rfl

/-- Pull back a single matching identity along an equivalence over the base field. -/
def CyclicInductionMatchingUpperStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p) (L : PadicField.{w} p)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [FiniteDimensional F.Carrier E.Carrier]
    [Algebra F.Carrier L.Carrier] [IsScalarTower (Padic p) F.Carrier L.Carrier]
    [FiniteDimensional F.Carrier L.Carrier] {d m n : ℕ}
    (e : E.Carrier ≃ₐ[F.Carrier] L.Carrier) (he : Continuous e) (he' : Continuous e.symm)
    (b : Module.Basis (Fin d) F.Carrier E.Carrier) (h : n = m * d)
    (κ : F.Carrierˣ →* Circle) (σ : E.Carrier ≃ₐ[F.Carrier] E.Carrier) (x : E.Carrier)
    (μ : Measure (GeneralLinear n F.Carrier)) (μ' : Measure (GeneralLinear m E.Carrier))
    (φ : GeneralLinear n F.Carrier → ℂ) (f : GeneralLinear m L.Carrier → ℂ)
    (γ : GeneralLinear m E.Carrier),
    let c := generalLinearRingEquiv (n := m) e.toRingEquiv he he'
    let b' := basisUnderRingEquiv (RingEquiv.refl F.Carrier) e.toRingEquiv (fun a => e.commutes a) b
    KappaMatchAtRank F L b' h κ (e.autCongr σ) (e x) μ (μ'.map c) φ f (c γ) →
    KappaMatchAtRank F E b h κ σ x μ μ' φ (f ∘ c) γ

set_option maxHeartbeats 900000 in
theorem cyclicInductionMatchingUpper : CyclicInductionMatchingUpperStatement.{u,v,w} := by
  intro p _ F E L _ _ _ _ _ _ d m n e he he' b h κ σ x μ μ' φ f γ c b' hm
  have hσ (y : E.Carrier) : e (σ y) = (e.autCongr σ) (e y) := by
    change e (σ y) = e (σ (e.symm (e y)))
    rw [e.symm_apply_apply]
  have hfactor : inductionTransferFactor b' κ (e.autCongr σ) (e x) (c γ) =
      inductionTransferFactor b κ σ x γ := by
    have hk : κ.comp (Units.map (RingEquiv.refl F.Carrier).toMonoidHom) = κ := by
      ext a
      rfl
    exact (inductionTransferFactor_ringEquiv (RingEquiv.refl F.Carrier) e.toRingEquiv
      (fun a => e.commutes a) continuous_id continuous_id he he' σ (e.autCongr σ) hσ b κ x γ).trans
        (congrArg (fun k => inductionTransferFactor b k σ x γ) hk)
  have hc (y : GeneralLinear m E.Carrier) :
      restrictionEmbeddingAtRank b' h (c y) = restrictionEmbeddingAtRank b h y := by
    exact congrArg (GeneralLinear.reindex (R := F.Carrier) (finCongr h)).symm
      (restrictionEmbedding_upperEquiv e he he' b y)
  let MatchesAt (g : GeneralLinear n F.Carrier) : Prop :=
    ∀ (μH : Measure (glCentralizer (c γ))) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (μG : Measure (glCentralizer g)) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
      (νH : Measure (LeftQuotient (glCentralizer (c γ)))) (νG : Measure (LeftQuotient (glCentralizer g))),
      IsCompatible _ (μ'.map c) μH νH → IsCompatible _ μ μG νG →
      μH.map (fun a => restrictionEmbeddingAtRank b' h a.val) = μG.map Subtype.val →
      inductionTransferFactor b κ σ x γ * kappaOrbitalIntegral κ g νG φ = orbitalIntegral (c γ) νH f
  have hm' : MatchesAt (restrictionEmbeddingAtRank b h γ) := by
    rw [← hc]
    unfold MatchesAt
    rw [← hfactor]
    exact hm
  intro μH _ _ μG _ _ νH νG hνH hνG hmap
  let t := centralizerEquiv c γ
  let η := μH.map t
  let ξ := νH.map (quotientEquiv c γ)
  let : η.IsHaarMeasure := t.isHaarMeasure_map μH
  let : η.IsMulRightInvariant := isMulRightInvariant_map t μH
  have hmap' : η.map (fun a : glCentralizer (c γ) => restrictionEmbeddingAtRank b' h a.val) =
      μG.map Subtype.val := by
    have ht : Measurable (⇑t) := t.continuous.measurable
    have hr : Measurable (fun a : glCentralizer (c γ) => restrictionEmbeddingAtRank b' h a.val) :=
      (continuous_restrictionEmbeddingAtRank F L h b').measurable.comp measurable_subtype_coe
    unfold η
    rw [Measure.map_map hr ht]
    simpa only [Function.comp_def, t, centralizerEquiv, twistedCentralizerEquiv_apply_coe, hc] using hmap
  have hresult := hm' η μG ξ νG (isCompatible_map c γ μ' μH νH hνH) hνG hmap'
  have ho : orbitalIntegral (c γ) ξ f = orbitalIntegral γ νH (f ∘ c) :=
    (integrable_and_twistedOrbitalIntegral_map_equiv c
      (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) γ νH f).2
  exact hresult.trans ho

end Langlands.BaseChange
