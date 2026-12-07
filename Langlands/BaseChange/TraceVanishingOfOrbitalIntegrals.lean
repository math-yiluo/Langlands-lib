import Langlands.BaseChange.EllipticTraceDeterminationReduction
import Langlands.BaseChange.EllipticTraceDetermination

/-!
# Traces of test functions whose regular semisimple orbital integrals vanish

For a nonarchimedean local field `F` of characteristic zero, the trace of an irreducible
admissible representation of `GL_n(F)` vanishes at every locally constant compactly supported
function whose orbital integrals vanish at every regular semisimple element. This follows from
Harish-Chandra's local integrability of characters (`characterLocalIntegrability`) and the
Library's ordinary Weyl decomposition of integrals over the regular semisimple set
(Henniart–Lemaire 2011, II.2.10, formula (2)). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped BigOperators

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- **Traces are determined by regular semisimple orbital integrals.** For a nonarchimedean
local field `F` of characteristic zero and a Haar measure `μ` on `GL_n(F)` (Borel σ-algebra):
if every orbital integral of a Schwartz–Bruhat function `f` at a regular semisimple element
vanishes (for every right Haar measure on the centralizer and every measure on the quotient
compatible with `μ` and it), then `tr ρ(f) = 0` for every irreducible admissible
representation `ρ` of `GL_n(F)`. -/
def TraceVanishingOfOrbitalIntegralsStatement.{u, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : IsAdmissible ρ), ρ.IsIrreducible →
      ∀ f : SchwartzBruhat (GeneralLinear n F),
        (∀ γ : GeneralLinear n F, IsRegularSemisimple γ →
          ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
            (νγ : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μγ νγ →
              orbitalIntegral γ νγ (f : GeneralLinear n F → ℂ) = 0) →
        Character.distribution μ ρ hρ f = 0

/-- Proof of `TraceVanishingOfOrbitalIntegralsStatement`. Let `Θ` be the character function of
`ρ` (`characterLocalIntegrability`). The trace at `f` is `∫ f Θ`, which is the integral over the
regular semisimple set; the ordinary Weyl decomposition writes it as a sum over tori of
integrals over their regular points of orbital integrals of `f Θ`. At a regular point `t` the
function `Θ` is constant on the conjugacy class of `t`, so the orbital integral of `f Θ` is
`Θ t` times the orbital integral of `f`, which vanishes. -/
theorem traceVanishingOfOrbitalIntegrals.{u, uV} :
    TraceVanishingOfOrbitalIntegralsStatement.{u, uV} := by
  intro F _ _ _ _ _ n μ _ V _ _ ρ hρ hirr f hf
  classical
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F n
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  obtain ⟨Θ, hΘ, hΘloc⟩ := characterLocalIntegrability.{u, uV} F n ρ hρ hirr
  have hΘconj (t : GeneralLinear n F) (ht : IsRegularSemisimple t) (x : GeneralLinear n F)
      (hxt : IsRegularSemisimple (x⁻¹ * t * x)) : Θ (x⁻¹ * t * x) = Θ t :=
    (hΘ.hasCharacterValue (hΘloc _ hxt)).unique ((hΘ.hasCharacterValue (hΘloc t ht)).conjugate x)
  rw [(hΘ μ).2 f]
  let g : GeneralLinear n F → ℂ := fun x => f x * Θ x
  have hg : Integrable g μ :=
    (hΘ μ).1.integrable_smul_left_of_hasCompactSupport f.locallyConstant.continuous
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
      g (T.val.ordinaryOrbitMap (q, t)) = Θ t.val.val * f (T.val.ordinaryOrbitMap (q, t)) := by
    induction q using Quotient.inductionOn with
    | h x =>
      have hreg := T.val.isRegularSemisimple_ordinaryOrbitMap (Quotient.mk _ x, t)
      change f (x⁻¹ * t.val.val * x) * Θ (x⁻¹ * t.val.val * x) =
        Θ t.val.val * f (x⁻¹ * t.val.val * x)
      rw [hΘconj t.val.val t.property x hreg, mul_comm]
  have hinner : ∫ q, g (T.val.ordinaryOrbitMap (q, t)) ∂νT T.val = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    obtain ⟨μγ, h1, h2, νγ, hc, -, hγ⟩ :=
      T.val.exists_orbitalIntegral_eq μ (μT T.val) (νT T.val) (hνT T.val) t
    rw [← hγ f, hf t.val.val t.property μγ νγ hc, mul_zero]
  change WeylTorus.ordinaryOrbitIntegrand T.val (νT T.val) T.val.discriminantWeight g t = 0
  rw [WeylTorus.ordinaryOrbitIntegrand, hinner, smul_zero, smul_zero]

end Langlands.BaseChange
