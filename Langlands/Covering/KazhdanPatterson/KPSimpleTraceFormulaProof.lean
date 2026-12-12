import Langlands.Covering.KazhdanPatterson.KPSplitCentreAutomorphicQuotient
import Langlands.Analysis.OperatorTraceIsometry
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Langlands.TraceFormula.AbstractSimpleTwistedProof
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction

/-! # The simple trace formula for the Kazhdan–Patterson covering group -/

noncomputable section

open Filter MeasureTheory NumberField Set Topology
open scoped CompactlySupported

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
attribute [local instance] trivialCoefficientAction
set_option autoImplicit false

section Convolution

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (Γ : Subgroup G) [DiscreteTopology Γ] [MeasurableSpace (LeftQuotient Γ)]
  [BorelSpace (LeftQuotient Γ)] (ν : Measure (LeftQuotient Γ))
  (hν : IsCompatible Γ μ Measure.count ν)
  (R : Representation ℂ G E) (U : Lp ℂ 2 ν ≃ₗᵢ[ℂ] E)
  (hU : ∀ g φ, U (quotientRightRegular Γ ν hν.right_invariant g φ) = R g (U φ))

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [CompleteSpace E]
  [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [DiscreteTopology Γ] [BorelSpace (LeftQuotient Γ)] in
include hU in
private theorem conjugate_integral (f : G → ℂ) (φ : Lp ℂ 2 ν) :
    U (∫ g, f g • quotientRightRegular Γ ν hν.right_invariant g φ ∂μ) =
      ∫ g, f g • R g (U φ) ∂μ := by
  change U.toContinuousLinearEquiv (∫ g, f g • quotientRightRegular Γ ν hν.right_invariant g φ ∂μ) = _
  rw [← ContinuousLinearEquiv.integral_comp_comm]
  apply integral_congr_ae
  exact Eventually.of_forall fun g => by
    change U (f g • quotientRightRegular Γ ν hν.right_invariant g φ) = _
    rw [map_smul, hU]

include hU in
set_option maxHeartbeats 800000 in
private theorem trace_convolution
    (f₁ f₂ : C_c(G, ℂ))
    (h₁ : ∃ T : E →L[ℂ] E, (∀ φ, T φ = ∫ g, f₁ g • R g φ ∂μ) ∧ IsHilbertSchmidt T)
    (h₂ : ∃ T : E →L[ℂ] E, (∀ φ, T φ = ∫ g, f₂ g • R g φ ∂μ) ∧ IsHilbertSchmidt T)
    (m : ℕ) (δ : Fin m → G) (hδ : ∀ j, δ j ∈ Γ)
    (hpair : ∀ j k, IsTwistedConjugate Γ (MonoidHom.id G) (δ j) (δ k) → j = k)
    (hgeom : ∀ j, IsCompactTwistedCentralizerQuotient Γ (ContinuousMulEquiv.refl G) (δ j) ∧
      IsClosed (TwistedOrbit (ContinuousMulEquiv.refl G) (δ j))) :
    let f := fun g => ∫ a, f₁ a * f₂ (a⁻¹ * g) ∂μ
    (∀ γ ∈ Γ, (∃ x : G, f (x⁻¹ * γ * x) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id G) (δ j) γ) →
    ∃ T : E →L[ℂ] E, (∀ φ, T φ = ∫ g, f g • R g φ ∂μ) ∧ IsTraceClass T ∧
      ∀ [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (δ j)))]
        [∀ j, BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id _) (δ j)))]
        [∀ j, MeasurableSpace (LeftQuotient
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j))))]
        [∀ j, BorelSpace (LeftQuotient
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j))))]
        (μC : ∀ j, Measure (twistedCentralizer (MonoidHom.id _) (δ j)))
        [∀ j, (μC j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μC j)]
        [∀ j, (μC j).IsOpenPosMeasure]
        (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id _) (δ j))))
        (νΓC : ∀ j, Measure (LeftQuotient
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j))))),
        (∀ j, Langlands.QuotientIntegration.IsCompatible
          (twistedCentralizer (MonoidHom.id _) (δ j)) μ (μC j) (νC j)) →
        (∀ j, Langlands.QuotientIntegration.IsCompatible
          (Γ.subgroupOf (twistedCentralizer (MonoidHom.id _) (δ j)))
          (μC j) Measure.count (νΓC j)) →
        (∀ j, νΓC j Set.univ ≠ ⊤) ∧
        (∀ j, Integrable (twistedOrbitFunction (MonoidHom.id _) (δ j) f) (νC j)) ∧
        operatorTrace T = ∑ j, ((νΓC j Set.univ).toReal : ℂ) * orbitalIntegral (δ j) (νC j) f := by
  intro f hcover
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := leftQuotient_locallyCompactSpace Γ
  let := hν.regular
  let π := quotientRightRegular Γ ν hν.right_invariant
  have hn := norm_quotientRightRegular_apply Γ ν hν.right_invariant
  have ha := aestronglyMeasurable_quotientRightRegular_apply Γ ν hν.right_invariant μ
  let I := integratedIsometricAction μ π hn ha
  have hconj := conjugate_integral μ Γ ν hν R U hU
  have hhs (w : G → ℂ) (hw : Integrable w μ)
      (h : ∃ T : E →L[ℂ] E, (∀ φ, T φ = ∫ g, w g • R g φ ∂μ) ∧ IsHilbertSchmidt T) :
      IsHilbertSchmidt (I w hw) := by
    obtain ⟨T, ht, hT⟩ := h
    have he : I w hw = isometryConj U.symm T := by
      refine ContinuousLinearMap.ext fun φ => ?_
      apply U.injective
      change U (∫ g, w g • π g φ ∂μ) = U (U.symm (T (U φ)))
      rw [U.apply_symm_apply, ht]
      exact hconj w φ
    rw [he]
    exact isHilbertSchmidt_isometryConj _ _ hT
  let fc : C_c(G, ℂ) := ⟨⟨f, continuous_convolution_compactlySupported μ f₁ f₂⟩,
    hasCompactSupport_convolution_compactlySupported μ f₁ f₂⟩
  have hf : Integrable f μ := fc.continuous.integrable_of_hasCompactSupport fc.hasCompactSupport
  have ht : IsTraceClass (I f hf) := by
    have hi₁ := f₁.continuous.integrable_of_hasCompactSupport (μ := μ) f₁.hasCompactSupport
    have hi₂ := f₂.continuous.integrable_of_hasCompactSupport (μ := μ) f₂.hasCompactSupport
    obtain ⟨_, heq⟩ := integratedActionConvolution G (Lp ℂ 2 ν) μ π hn ha f₁ f₂ hi₁ hi₂
    change I f hf = (I f₁ hi₁).comp (I f₂ hi₂) at heq
    rw [heq]
    exact hilbertSchmidtProductTraceClass _ _ _ _ (hhs _ hi₂ h₂) (hhs _ hi₁ h₁)
  refine ⟨isometryConj U (I f hf), ?_, isTraceClass_isometryConj U _ ht, ?_⟩
  · intro φ
    obtain ⟨x, rfl⟩ := U.surjective φ
    rw [isometryConj_apply]
    exact hconj f x
  intro mC bC mΓC bΓC μC hright hfinite hopen νC νΓC hνC hνΓC
  let θ := ContinuousMulEquiv.refl G
  have hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ := fun _ => Iff.rfl
  have hid : ((quotientAutomorphism Γ θ hθ).symm : LeftQuotient Γ → LeftQuotient Γ) = id := by
    funext a
    induction a using Quotient.inductionOn with
    | h x => rfl
  have hp : MeasurePreserving (quotientAutomorphism Γ θ hθ).symm ν ν := by
    rw [hid]
    exact MeasurePreserving.id ν
  have htw : twistOperator Γ θ hθ ν hp = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
    refine ContinuousLinearMap.ext fun φ => Lp.ext ((twistOperator_coeFn Γ θ hθ ν hp φ).trans
      (Eventually.of_forall fun a => ?_))
    rw [hid]
    rfl
  have hv : ∀ j, νΓC j Set.univ ≠ ⊤ := by
    intro j
    let : CompactSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer (MonoidHom.id G) (δ j)))) :=
      (hgeom j).1
    let := (hνΓC j).regular
    exact isCompact_univ.measure_lt_top.ne
  have hi : ∀ j, Integrable (twistedOrbitFunction (MonoidHom.id G) (δ j) f) (νC j) := by
    intro j
    let := (hνC j).regular
    exact @twistedOrbitFunction_integrable_of_isClosed G _ _ θ (δ j) _ _ _ _ (hgeom j).2
      (mC j) (bC j) (νC j) (hνC j).regular.toIsFiniteMeasureOnCompacts f
      fc.continuous fc.hasCompactSupport
  refine ⟨hv, hi, ?_⟩
  have hs := exists_isCompact_twistedSupport Γ θ δ (fun j => (hgeom j).1)
    (fun j => (hgeom j).2) f fc.hasCompactSupport hcover
  have htc : IsTraceClass ((I f hf).comp (twistOperator Γ θ hθ ν hp)) := by
    rwa [htw, ContinuousLinearMap.comp_id]
  have key := @abstractSimpleTwistedTraceFormula G _ _ _ _ _ _ _ _ μ _ _ Γ _ _ _ ν hν θ hθ
    (MeasurePreserving.id _) hp π hn ha (quotientRightRegular_coeFn Γ ν hν.right_invariant)
    fc htc hs m (fun j => ⟨δ j, hδ j⟩) hpair hcover mC bC mΓC bΓC μC hright hfinite hopen
    νC νΓC hνC hνΓC hv hi
  rw [htw, ContinuousLinearMap.comp_id] at key
  exact (operatorTrace_isometryConj U _ ht).trans key

end Convolution

set_option maxHeartbeats 1600000 in
/-- The simple trace formula for the number field Kazhdan–Patterson covering group,
with the supplied right-invariant measure on the automorphic quotient. -/
theorem kpSimpleTraceFormula : KPSimpleTraceFormulaStatement := by
  intro K _ _ _ n _ hζ r' _ c hc ρ J hJ s hs hcoeff hTor D σ _ _ hOpen hπ ν hν hn hfin
    Γ R μ _ _ _ v f₁ f₂ hc₁ hs₁ hc₂ hs₂ _ h₁ h₂ f hell
  let G := D.cocycle.Extension ⧸ kpSplitCentreLift D
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  have hr : r' + 1 ≠ 0 := Nat.succ_ne_zero _
  have hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a => Subtype.ext a.property
  have hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (r' + 1) γ :=
    WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let : T2Space G := kpSplitCentreQuotient_t2Space D hOpen hπ hr hA
  obtain ⟨hsc, hlc⟩ := kpSplitCentreQuotient_countable_lc D hOpen hπ
  let : DiscreteTopology Γ := kpSplitCentreRational_discreteTopology D σ hσ hOpen hπ hr
  let : MeasurableSpace (LeftQuotient Γ) := borel _
  let : BorelSpace (LeftQuotient Γ) := ⟨rfl⟩
  obtain ⟨ν₀, hν₀, U, hU⟩ := exists_kpSplitCentreQuotient_intertwiner D σ hOpen ν hν hn μ
  let w₁ : C_c(G, ℂ) := ⟨⟨f₁, hc₁⟩, hs₁⟩
  let w₂ : C_c(G, ℂ) := ⟨⟨f₂, hc₂⟩, hs₂⟩
  have hf : HasCompactSupport f := hasCompactSupport_convolution_compactlySupported μ w₁ w₂
  obtain ⟨m, γ, hpair, he, hcover⟩ :=
    kpSplitCentreRational_representatives D σ hσ hOpen hπ hr v f hell hf
  let δ : Fin m → G := fun j => QuotientGroup.mk (σ (γ j))
  have hδ (j : Fin m) : δ j ∈ Γ := ⟨_, ⟨γ j, rfl⟩, rfl⟩
  have hgeom (j : Fin m) := kpSplitCentreRational_compact_closed D σ hσ hOpen hπ hr hA
    (γ j) (he j).1
  have hcover' : ∀ a ∈ Γ, (∃ x : G, f (x⁻¹ * a * x) ≠ 0) →
      ∃ j, IsTwistedConjugate Γ (MonoidHom.id G) (δ j) a := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact hcover a
  obtain ⟨T, ht, htc, htr⟩ := trace_convolution μ Γ ν₀ hν₀ R U hU w₁ w₂ h₁ h₂ m δ hδ hpair
    hgeom hcover'
  exact ⟨T, ht, htc, m, γ, hpair, he, hcover, htr⟩

end Langlands.KazhdanPatterson
