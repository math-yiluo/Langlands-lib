import Langlands.BaseChange.EllipticTraceDeterminationReduction
import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction

/-!
# Integrals against class functions vanishing on the regular elliptic set

For a nonarchimedean local field `F` of characteristic zero, `GL_n(F)` with a Haar measure `μ`,
a locally integrable function `Θ` that is invariant under conjugation at the regular semisimple
elements and vanishes at the regular elliptic elements, and a test function `f` whose orbital
integrals vanish off the regular elliptic set, `∫ f Θ dμ = 0`
(`integral_mul_eq_zero_of_eq_zero_on_regularElliptic`). The proof is the ordinary Weyl
decomposition of integrals over the regular semisimple set (Henniart–Lemaire 2011, II.2.10,
formula (2)). As a consequence, the trace at such an `f` of an admissible representation with a
character function constant near every regular semisimple element is the integral of `f` times the character function over the regular elliptic set
(`distribution_eq_integral_regularElliptic_indicator`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Let `F` be a nonarchimedean local field of characteristic zero and `μ` a Haar measure on
`GL_n(F)` (Borel σ-algebra). Let `Θ` be locally integrable, invariant under conjugation at the
regular semisimple elements (`Θ (x⁻¹ t x) = Θ t` when `t` and `x⁻¹ t x` are regular semisimple)
and zero at the regular elliptic elements. If the orbital integrals of the test function `f`
vanish off the regular elliptic set, then `∫ f Θ dμ = 0`. -/
theorem integral_mul_eq_zero_of_eq_zero_on_regularElliptic
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (Θs : GeneralLinear n F → ℂ),
      LocallyIntegrable Θs μ →
      (∀ t : GeneralLinear n F, IsRegularSemisimple t → ∀ x : GeneralLinear n F,
        IsRegularSemisimple (x⁻¹ * t * x) → Θs (x⁻¹ * t * x) = Θs t) →
      (∀ g : GeneralLinear n F, IsRegularElliptic g → Θs g = 0) →
      ∀ f : SchwartzBruhat (GeneralLinear n F),
        OrbitalIntegralsVanishOffElliptic μ (f : GeneralLinear n F → ℂ) →
        ∫ x, f x * Θs x ∂μ = 0 := by
  classical
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro μ _ Θs hΘsli hΘconj hΘsell f hf
  let g : GeneralLinear n F → ℂ := fun x => f x * Θs x
  have hg : Integrable g μ :=
    hΘsli.integrable_smul_left_of_hasCompactSupport f.locallyConstant.continuous
      f.hasCompactSupport
  obtain ⟨S, hS⟩ := WeylTorus.exists_isRepresentativeSet F n
  choose μT hμTH hμTR νT hνT using fun T : WeylTorus F n => T.exists_ordinaryMeasures μ
  have hregOpen : IsOpen {g : GeneralLinear n F | IsRegularSemisimple g} :=
    (regularSemisimpleOpenConull F n).1
  have hregT (T : WeylTorus F n) : MeasurableSet T.regularPoints :=
    (hregOpen.preimage continuous_subtype_val).measurableSet
  have hordT (T : WeylTorus F n) : T.HasOrdinaryLocalPushforwards μ
      (T.weightedOrdinaryOrbitMeasure (νT T) ((μT T).comap Subtype.val)
        T.discriminantWeight) := by
    have := hμTH T
    have := hμTR T
    exact ordinaryWeylHaarLocalPushforwards F n μ T (μT T) (νT T) (hνT T)
  have hμTσ (T : WeylTorus F n) : SigmaFinite (μT T) := by
    have := hμTH T
    let _ : LocallyCompactSpace T.val := T.isClosed_val.locallyCompactSpace
    let _ : SecondCountableTopology T.val :=
      inferInstanceAs (SecondCountableTopology ↥(T.val : Set (GeneralLinear n F)))
    infer_instance
  have hνTSF (T : WeylTorus F n) : SFinite (νT T) := by
    let _ := leftQuotient_locallyCompactSpace T.val
    let _ : SecondCountableTopology (LeftQuotient T.val) :=
      _root_.Topology.IsOpenQuotientMap.secondCountableTopology
        (leftQuotient_isOpenQuotientMap T.val)
    have := (hνT T).regular
    infer_instance
  have hτSF (T : WeylTorus F n) :
      SFinite ((μT T).comap (Subtype.val : T.regularPoints → _)) := by
    have := hμTσ T
    have : SigmaFinite ((μT T).comap (Subtype.val : T.regularPoints → _)) :=
      SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
        (by rw [map_comap_subtype_coe (hregT T)]; infer_instance)
    infer_instance
  have hne (T : WeylTorus F n) (t : T.regularPoints) : weylDiscriminant t.val.val ≠ 0 := by
    obtain ⟨hunit, hdet⟩ := det_ordinaryWeylDifferential t.val.val t.property
    exact hdet ▸ hunit.ne_zero
  have hwm (T : WeylTorus F n) : Measurable T.discriminantWeight :=
    (T.isLocallyConstant_discriminantWeight (hne T)).continuous.measurable
  obtain ⟨-, -, -, hEq⟩ := ordinaryWeylIntegralDecomposition F n μ S hS
    (fun T => νT T.val) (fun T => (μT T.val).comap Subtype.val)
    (fun T => T.val.discriminantWeight) (fun T => hνTSF T.val) (fun T => hτSF T.val)
    (fun T => hwm T.val)
    (fun T => Filter.Eventually.of_forall fun t => T.val.discriminantWeight_pos t (hne T.val t))
    (fun T => hordT T.val) g hg.integrableOn
  have hFull : ∫ x, g x ∂μ = ∫ x in {g | IsRegularSemisimple g}, g x ∂μ := by
    refine (setIntegral_eq_integral_of_ae_compl_eq_zero ?_).symm
    have hnull := (regularSemisimpleOpenConull F n).2 μ
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hx'
    exact absurd (not_not.1 hx) hx'
  change ∫ x, g x ∂μ = 0
  rw [hFull, hEq]
  refine (tsum_congr fun T => ?_).trans tsum_zero
  refine (integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
  have := hμTH T.val
  have := hμTR T.val
  have hpt (q : LeftQuotient T.val.val) :
      g (T.val.ordinaryOrbitMap (q, t)) = Θs t.val.val * f (T.val.ordinaryOrbitMap (q, t)) := by
    induction q using Quotient.inductionOn with
    | h x =>
      have hreg := T.val.isRegularSemisimple_ordinaryOrbitMap (Quotient.mk _ x, t)
      change f (x⁻¹ * t.val.val * x) * Θs (x⁻¹ * t.val.val * x) =
        Θs t.val.val * f (x⁻¹ * t.val.val * x)
      rw [hΘconj t.val.val t.property x hreg, mul_comm]
  have hinner : ∫ q, g (T.val.ordinaryOrbitMap (q, t)) ∂νT T.val = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    by_cases he : IsRegularElliptic t.val.val
    · rw [hΘsell _ he, zero_mul]
    · obtain ⟨μγ, h1, h2, νγ, hc, -, hγ⟩ :=
        T.val.exists_orbitalIntegral_eq μ (μT T.val) (νT T.val) (hνT T.val) t
      rw [← hγ f, hf t.val.val t.property he μγ νγ hc, mul_zero]
  change WeylTorus.ordinaryOrbitIntegrand T.val (νT T.val) T.val.discriminantWeight g t = 0
  rw [WeylTorus.ordinaryOrbitIntegrand, hinner, smul_zero, smul_zero]

/-- Let `ρ` be an admissible representation of `GL_n(F)` (`F` a nonarchimedean local field of
characteristic zero), `Θ` a character function of `ρ` that is constant near every
regular semisimple element, and `f` a test function whose orbital integrals vanish off the
regular elliptic set. Then the trace of `ρ(f)` is the integral of `f Θ` over the regular
elliptic set. -/
theorem distribution_eq_integral_regularElliptic_indicator
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] {V : Type uV} [AddCommGroup V]
      [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ)
      (Θ : GeneralLinear n F → ℂ), IsCharacterFunction ρ hρ Θ →
      (∀ g : GeneralLinear n F, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g) →
      ∀ f : SchwartzBruhat (GeneralLinear n F),
        OrbitalIntegralsVanishOffElliptic μ (f : GeneralLinear n F → ℂ) →
        Character.distribution μ ρ hρ f =
          ∫ x, f x * {g : GeneralLinear n F | IsRegularElliptic g}.indicator Θ x ∂μ := by
  classical
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  intro μ _ V _ _ ρ hρ Θ hΘ hΘloc f hf
  let E : Set (GeneralLinear n F) := {g | IsRegularElliptic g}
  have hEm : MeasurableSet E := (isOpen_regularElliptic F n).measurableSet
  have hli : LocallyIntegrable Θ μ := (hΘ μ).1
  have hint (s : Set (GeneralLinear n F)) (hs : MeasurableSet s) :
      Integrable (fun x => f x * s.indicator Θ x) μ :=
    (hli.indicator hs).integrable_smul_left_of_hasCompactSupport f.locallyConstant.continuous
      f.hasCompactSupport
  have hconj (t : GeneralLinear n F) (ht : IsRegularSemisimple t) (x : GeneralLinear n F)
      (hxt : IsRegularSemisimple (x⁻¹ * t * x)) : Θ (x⁻¹ * t * x) = Θ t :=
    ((hΘ.hasCharacterValue (hΘloc _ hxt))).unique
      ((hΘ.hasCharacterValue (hΘloc t ht)).conjugate x)
  have hzero := integral_mul_eq_zero_of_eq_zero_on_regularElliptic F n μ (Eᶜ.indicator Θ)
    (hli.indicator hEm.compl)
    (by
      intro t ht x hxt
      have hiff : x⁻¹ * t * x ∈ Eᶜ ↔ t ∈ Eᶜ := by
        simp only [Set.mem_compl_iff, E, Set.mem_ofPred_eq]
        have := isRegularElliptic_mul_conj_inv_iff x⁻¹ t
        rw [inv_inv] at this
        exact not_congr this
      by_cases hmem : t ∈ Eᶜ
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hiff.2 hmem), hconj t ht x hxt]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h => hmem (hiff.1 h))])
    (fun g hg => Set.indicator_of_notMem (s := Eᶜ)
      (Set.notMem_compl_iff.2 (show g ∈ E from hg)) Θ) f hf
  have hsplit : (fun x => f x * Θ x) =
      fun x => f x * E.indicator Θ x + f x * Eᶜ.indicator Θ x := by
    funext x
    rw [← mul_add, Set.indicator_self_add_compl_apply]
  rw [(hΘ μ).2 f, hsplit, integral_add (hint E hEm) (hint Eᶜ hEm.compl), hzero, add_zero]

end Langlands.BaseChange
