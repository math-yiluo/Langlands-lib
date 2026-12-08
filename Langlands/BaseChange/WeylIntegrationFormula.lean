import Langlands.BaseChange.WeylIntegrationFormulaStatement
import Langlands.BaseChange.OrdinaryWeylIntegralDecomposition
import Langlands.BaseChange.OrdinaryWeylHaarLocalPushforwards
import Langlands.BaseChange.ConcordantIntegralComparison

/-! # The ordinary Weyl integration formula for `GL_n` -/

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.JacquetLanglands Langlands.QuotientIntegration Langlands.TraceFormula
open scoped ENNReal NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

private theorem transportOrdinaryMeasures
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    {g : GeneralLinear n F} {H : Subgroup (GeneralLinear n F)} (hH : H = glCentralizer g)
    (μ : Measure (GeneralLinear n F)) (μH : Measure H)
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (νH : Measure (LeftQuotient H)) (hνH : IsCompatible H μ μH νH)
    (p : LeftQuotient H → GeneralLinear n F)
    (hp : ∀ x, p (leftQuotientMap H x) = x⁻¹ * g * x) :
    ∃ (μC : Measure (glCentralizer g)) (ν : Measure (LeftQuotient (glCentralizer g))),
      (∃ (_ : μC.IsHaarMeasure) (_ : μC.IsMulRightInvariant),
        Measure.map Subtype.val μC = Measure.map Subtype.val μH ∧
        IsCompatible (glCentralizer g) μ μC ν) ∧
      ∀ f : GeneralLinear n F → ℂ,
        (Integrable (twistedOrbitFunction (MonoidHom.id _) g f) ν ↔
          Integrable (fun q => f (p q)) νH) ∧
        orbitalIntegral g ν f = ∫ q, f (p q) ∂νH := by
  subst H
  refine ⟨μH, νH, ⟨inferInstance, inferInstance, rfl, hνH⟩, fun f => ?_⟩
  have heq : twistedOrbitFunction (MonoidHom.id _) g f = fun q => f (p q) := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => exact (congrArg f (hp x)).symm
  simp only [orbitalIntegral, twistedOrbitalIntegral, heq, iff_self, and_self]

/-- The ordinary Weyl formula for arbitrary torus Haar measures and integrable functions. -/
theorem weylIntegrationFormula : WeylIntegrationFormulaStatement.{u} := by
  classical
  intro F _ _ _ _ n _ _ μ _ S hS μT hμT
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let _ : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant F n μ
  let _ : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let _ (T : S) : (μT T).IsHaarMeasure := hμT T
  let _ (T : S) : (μT T).IsMulRightInvariant :=
    T.val.isMulRightInvariant_of_isHaarMeasure (μT T)
  have hexists (T : S) : CompatibleMeasureExists T.val.val μ (μT T) := by
    let _ : LocallyCompactSpace T.val.val := T.val.isClosed_val.locallyCompactSpace
    let _ : SecondCountableTopology T.val.val :=
      inferInstanceAs (SecondCountableTopology ↥(T.val.val : Set (GeneralLinear n F)))
    let _ : (μT T).Regular :=
      Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure (μT T)
    exact compatibleMeasureExists T.val.val T.val.isClosed_val μ (μT T)
  choose νT hνT using hexists
  have hreg (T : S) : MeasurableSet T.val.regularPoints :=
    ((regularSemisimpleOpenConull F n).1.preimage continuous_subtype_val).measurableSet
  let τ (T : S) : Measure T.val.regularPoints := (μT T).comap Subtype.val
  have hτ (T : S) : SFinite (τ T) := by
    let _ : LocallyCompactSpace T.val.val := T.val.isClosed_val.locallyCompactSpace
    let _ : SecondCountableTopology T.val.val :=
      inferInstanceAs (SecondCountableTopology ↥(T.val.val : Set (GeneralLinear n F)))
    have : SigmaFinite (τ T) := SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
      (by dsimp only [τ]; rw [map_comap_subtype_coe (hreg T)]; infer_instance)
    infer_instance
  have hν (T : S) : SFinite (νT T) := by
    let _ := leftQuotient_locallyCompactSpace T.val.val
    let _ := _root_.Topology.IsOpenQuotientMap.secondCountableTopology
      (leftQuotient_isOpenQuotientMap T.val.val)
    have := (hνT T).regular
    infer_instance
  have hw (T : S) : Measurable T.val.discriminantWeight :=
    (T.val.isLocallyConstant_discriminantWeight T.val.weylDiscriminant_ne_zero).continuous.measurable
  have hexists' (T : S) (t : T.val.regularPoints) :=
    transportOrdinaryMeasures (T.val.glCentralizer_eq_of_regularPoint t).symm
      μ (μT T) (νT T) (hνT T) (fun q => T.val.ordinaryOrbitMap (q, t))
      (fun x => T.val.ordinaryOrbitMap_mk x t)
  choose μC ν hC horbit using hexists'
  refine ⟨fun T => T.val.finite_rationalWeylGroup, μC, ν, hC, fun f hf => ?_⟩
  obtain ⟨hinner, houter, hsum, hintegral⟩ :=
    ordinaryWeylIntegralDecomposition F n μ S hS νT τ (fun T => T.val.discriminantWeight)
      hν hτ hw (fun T => Filter.Eventually.of_forall fun t =>
        T.val.discriminantWeight_pos t (T.val.weylDiscriminant_ne_zero t))
      (fun T => ordinaryWeylHaarLocalPushforwards F n μ T.val (μT T) (νT T) (hνT T))
      f hf.integrableOn
  refine ⟨fun T => ?_, ?_⟩
  · have hP : ∀ᵐ γ ∂(μT T).restrict T.val.regularPoints, ∀ h : γ ∈ T.val.regularPoints,
        Integrable (twistedOrbitFunction (MonoidHom.id _) γ.val f) (ν T ⟨γ, h⟩) := by
      apply (ae_restrict_iff_subtype (hreg T)).mpr
      filter_upwards [hinner T] with t ht ht'
      exact (horbit T ⟨t.val, ht'⟩ f).1.mpr ht
    filter_upwards [(ae_restrict_iff' (hreg T)).mp hP] with γ hγ h
    exact hγ h h
  let G (T : S) (t : T.val.regularPoints) :=
    T.val.ordinaryOrbitIntegrand (νT T) T.val.discriminantWeight f t
  let H (T : S) (γ : T.val.val) : ℂ :=
    if h : γ ∈ T.val.regularPoints then
      (T.val.integrationWeight γ : ℂ) * orbitalIntegral γ.val (ν T ⟨γ, h⟩) f
    else 0
  change (∀ T, Integrable (H T) (μT T)) ∧
    Summable (fun T => ∫ γ, ‖H T γ‖ ∂μT T) ∧
    (∫ g, f g ∂μ) = ∑' T, ∫ γ, H T γ ∂μT T
  have hH (T : S) (t : T.val.regularPoints) : H T t.val = G T t := by
    dsimp only [H, G]
    rw [dite_eq_left t.property, (horbit T t f).2, WeylTorus.ordinaryOrbitIntegrand,
      smul_smul, Complex.real_smul]
    congr 2
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm, ← div_eq_mul_inv]
    rfl
  have hindicator {E : Type} [Zero E] (T : S) (ψ : ℂ → E) (hψ : ψ 0 = 0) :
      T.val.regularPoints.indicator (fun γ => ψ (H T γ)) = fun γ => ψ (H T γ) := by
    funext γ
    by_cases h : γ ∈ T.val.regularPoints
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      dsimp only [H]
      rw [dite_eq_right h, hψ]
  have hint {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : S) (ψ : ℂ → E) (hψ : ψ 0 = 0) :
      (∫ t, ψ (G T t) ∂τ T) = ∫ γ, ψ (H T γ) ∂μT T := by
    calc
      _ = ∫ t, ψ (H T t.val) ∂τ T :=
        integral_congr_ae (Filter.Eventually.of_forall fun t => congrArg ψ (hH T t).symm)
      _ = ∫ γ in T.val.regularPoints, ψ (H T γ) ∂μT T :=
        integral_subtype_comap (hreg T) (fun γ => ψ (H T γ))
      _ = _ := by
        rw [← integral_indicator (hreg T)]
        exact integral_congr_ae (Filter.Eventually.of_forall (congrFun (hindicator T ψ hψ)))
  refine ⟨fun T => ?_, ?_, ?_⟩
  · have hI : IntegrableOn (H T) T.val.regularPoints (μT T) :=
      (integrableOn_iff_comap_subtypeVal (hreg T)).mpr
        ((houter T).congr (Filter.Eventually.of_forall fun t => (hH T t).symm))
    have hEq : T.val.regularPoints.indicator (H T) = H T := hindicator T (id : ℂ → ℂ) rfl
    rw [← hEq]
    exact (integrable_indicator_iff (hreg T)).mpr hI
  · exact hsum.congr fun T => hint T (norm : ℂ → ℝ) norm_zero
  · have hconull : ∀ᵐ g ∂μ, g ∈ {g : GeneralLinear n F | IsRegularSemisimple g} := by
      borelize (GeneralLinear n F)
      simpa using (measure_eq_zero_iff_ae_notMem.mp ((regularSemisimpleOpenConull F n).2 μ))
    rw [← Measure.restrict_eq_self_of_ae_mem hconull, hintegral]
    exact tsum_congr fun T => hint T (id : ℂ → ℂ) rfl

end Langlands.BaseChange
