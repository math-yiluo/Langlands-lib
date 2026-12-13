import Langlands.BaseChange.Unitary.SimilitudeLeviUpperOrbital
import Langlands.BaseChange.TwistedOrbitalEquiv
import Langlands.BaseChange.TwistedOrbitalConjugation

/-! # Transport of orbital measures and ordinary leading tests -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open MeasureTheory Langlands.GeneralLinear Langlands.Unramified Langlands.TraceFormula
open Langlands.JacquetLanglands (IsRegularSemisimple)
open Langlands.QuotientIntegration Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

attribute [local instance high] generalLinearBorel leftQuotientMeasurableSpace
attribute [local instance] generalLinear_borelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_locallyCompactSpace

namespace OrbitalMeasuresAt
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] {θ : G →* G} {μ : Measure G} {x : G}
  (m : OrbitalMeasuresAt θ μ x)

/-- Simultaneous transport of the two measures along a group isomorphism. -/
def transport (e : G ≃ₜ* H) (τ : H →* H) (he : ∀ g, e (θ g) = τ (e g)) :
    OrbitalMeasuresAt τ (μ.map e) (e x) := by
  have := m.haar
  have := m.rightInvariant
  let c := twistedCentralizerEquiv e θ τ he x
  exact ⟨m.centralizer.map c, m.quotient.map (twistedOrbitQuotientEquiv e θ τ he x),
    c.isHaarMeasure_map _, isMulRightInvariant_map c _,
    isCompatible_map_twistedOrbit e θ τ he x μ _ _ m.compatible⟩

/-- Transport the two measures under a change of twisted orbit representative. -/
def conjugate [μ.IsMulLeftInvariant] (a : G) : OrbitalMeasuresAt θ μ (twistedConj θ a x) := by
  have := m.haar
  have := m.rightInvariant
  let c := twistedCentralizerConj θ x a
  have := isMulRightInvariant_map c m.centralizer
  exact ⟨m.centralizer.map c, m.quotient.map (twistedOrbitQuotientConj θ x a),
    c.isHaarMeasure_map _, this,
    isCompatible_map_twistedConj θ x a _ _ μ rfl _ m.compatible⟩

/-- Forms of the pushforward identities that take an arbitrary target point
and ambient measure, avoiding casts in the orbital integrals. -/
theorem exists_transport (e : G ≃ₜ* H) (τ : H →* H) (he : ∀ g, e (θ g) = τ (e g))
    {ν : Measure H} (hν : ν = μ.map e) {y : H} (hy : y = e x) :
    ∃ n : OrbitalMeasuresAt τ ν y,
      n.centralizer.map Subtype.val = m.centralizer.map (fun t => e t.val) ∧
      ∀ f : H → ℂ, (Integrable (twistedOrbitFunction τ y f) n.quotient ↔
        Integrable (twistedOrbitFunction θ x (f ∘ e)) m.quotient) ∧
        twistedOrbitalIntegral τ y n.quotient f = twistedOrbitalIntegral θ x m.quotient (f ∘ e) := by
  subst ν y
  refine ⟨m.transport e τ he, ?_, integrable_and_twistedOrbitalIntegral_map_equiv e θ τ he x _⟩
  let c := twistedCentralizerEquiv e θ τ he x
  change (m.centralizer.map c).map Subtype.val = _
  have hc : Measurable (⇑c) := c.continuous.measurable
  rw [Measure.map_map measurable_subtype_coe hc]
  rfl

theorem exists_conjugate [μ.IsMulLeftInvariant] (a : G) {y : G} (hy : y = twistedConj θ a x) :
    ∃ n : OrbitalMeasuresAt θ μ y,
      n.centralizer.map Subtype.val = m.centralizer.map (fun t => a⁻¹ * t.val * a) ∧
      ∀ f : G → ℂ, (Integrable (twistedOrbitFunction θ y f) n.quotient ↔
        Integrable (twistedOrbitFunction θ x f) m.quotient) ∧
        twistedOrbitalIntegral θ y n.quotient f = twistedOrbitalIntegral θ x m.quotient f := by
  subst y
  refine ⟨m.conjugate a, ?_, twistedOrbitalIntegral_map_conj θ x a _⟩
  let c := twistedCentralizerConj θ x a
  change (m.centralizer.map c).map Subtype.val = _
  have hc : Measurable (⇑c) := c.continuous.measurable
  rw [Measure.map_map measurable_subtype_coe hc]
  exact congrArg (fun f => m.centralizer.map f) (funext (twistedCentralizerConj_apply_coe θ x a))

end OrbitalMeasuresAt
namespace UnramifiedSimilitudeDatum

open OrbitalMeasuresAt SimilitudeModel

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)
  (hE : IsField E.base.M) (w : E.base.unitary.W) {k r : ℕ}

local notation "K" => E.base.unitary.B w
local notation "KT" => CharZeroLocalField.topologicalData K
local notation "e" => E.linearBlockBaseEquiv hE w k

set_option maxHeartbeats 1400000 in
/-- The same ordinary functional evaluates all double cosets at a conjugate
of the reference block when the centralizer measure is transported with it. -/
theorem exists_baseLeadingOrbit {x : GeneralLinear k (E.base.unitary.B w)}
    (hx : IsRegularSemisimple x) (m : FieldOrbit x) (hk : k = r + 1)
    {y : GeneralLinear k E.base.M} (a : GeneralLinear k E.base.M)
    (ha : y = a⁻¹ * (e).symm x * a) :
    ∃ b : OrbitalMeasuresAt (MonoidHom.id _)
        (Measure.haarMeasure (levelPositiveCompacts (E.base.linearBlockLevel k))) y,
      b.centralizer.map Subtype.val = m.centralizer.map
        (fun t => a⁻¹ * (e).symm t.val * a) ∧
      ∀ g : GeneralLinear k E.base.M,
        Integrable (twistedOrbitFunction (MonoidHom.id _) y
          (levelDoubleCoset (E.base.linearBlockLevel k) g)) b.quotient ∧
        twistedOrbitalIntegral (MonoidHom.id _) y b.quotient
          (levelDoubleCoset (E.base.linearBlockLevel k) g) =
          sphericalOrbital hx m hk (E.baseLeadingTest hE w hk g) := by
  obtain ⟨b, hb, hv⟩ := m.exists_transport (e).symm (MonoidHom.id _) (fun _ => rfl)
    (E.linearBlockHaar_eq_map_base hE w k) rfl
  obtain ⟨c, hc, hu⟩ := b.exists_conjugate a (y := y) ha
  refine ⟨c, ?_, ?_⟩
  · let f := fun t : GeneralLinear k E.base.M => a⁻¹ * t * a
    have hf : Measurable f := (show Continuous f by unfold f; fun_prop).measurable
    have hm : Measurable (fun t : twistedCentralizer (MonoidHom.id _) x => (e).symm t.val) :=
      ((e).symm.continuous.comp continuous_subtype_val).measurable
    rw [hc]
    change b.centralizer.map (f ∘ Subtype.val) = _
    rw [← Measure.map_map hf measurable_subtype_coe, hb, Measure.map_map hf hm]
    rfl
  · subst k
    intro g
    let φ := levelDoubleCoset (E.base.linearBlockLevel (r+1)) g
    let t := E.baseLeadingTest hE w rfl g
    have hv' := hv φ
    have heq : φ ∘ (E.linearBlockBaseEquiv hE w (r+1)).symm = sphericalValue r t := by
      funext u
      change levelDoubleCoset _ g _ = _
      rw [E.baseLeadingTest_value hE w, ContinuousMulEquiv.apply_symm_apply]
    rw [heq] at hv'
    refine ⟨(hu φ).1.mpr (hv'.1.mpr ?_), (hu φ).2.trans hv'.2⟩
    rw [show sphericalValue r t = ⇑(suppliedSphericalTest KT r t) from
      funext fun _ => (suppliedSphericalTest_apply KT r t _).symm]
    exact integrable_fieldOrbit hx m _

end UnramifiedSimilitudeDatum
end Langlands.BaseChange.Unitary
