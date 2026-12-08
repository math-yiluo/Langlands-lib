import Langlands.BaseChange.KappaRestrictionOrbitalLocalNonvanishingProof
import Langlands.JacquetLanglands.LocalCharacter

/-!
# A regularly supported test with nonzero weighted orbital integral

An ordinary regular orbital chart allows one to realize a nonzero
orbital integral for any locally constant character trivial on the
centralizer. The resulting Schwartz–Bruhat test has nonzero weighted
orbital integrals on an open regular neighborhood.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
open Langlands.TraceFormula
open SigmaLiftCharacterIdentity (coefficients)

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

/-- At a regular point where the weight is trivial on the centralizer,
some regularly supported Schwartz–Bruhat test has nonzero weighted orbital
integrals on an open neighborhood for every compatible choice of measures. -/
def RegularWeightedOrbitalNonvanishingTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (ω : GeneralLinear n F →* Circle), IsLocallyConstant (fun x => (ω x : ℂ)) →
    ∀ (γ₀ : GeneralLinear n F), IsRegularSemisimple γ₀ →
    (∀ t ∈ glCentralizer γ₀, ω t = 1) →
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
    ∃ φ : SchwartzBruhat (GeneralLinear n F), IsRegularSupported ⇑φ ∧
      ∃ U : Set (GeneralLinear n F), IsOpen U ∧ γ₀ ∈ U ∧
        ∀ γ ∈ U, IsRegularSemisimple γ ∧
          ∃ hωγ : ∀ t ∈ glCentralizer γ, ω t = 1,
            ∀ (μ' : Measure (GeneralLinear n F)) [μ'.IsHaarMeasure]
              (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
              (νγ : Measure (LeftQuotient (glCentralizer γ))),
              IsCompatible (glCentralizer γ) μ' μγ νγ →
                weightedOrbitalIntegral ω γ hωγ νγ ⇑φ ≠ 0

set_option maxHeartbeats 1500000 in
/-- Realize an ordinary orbital profile equal to one on a clopen coefficient
patch and multiply its test function by the inverse chart character. -/
theorem regularWeightedOrbitalNonvanishingTest :
    RegularWeightedOrbitalNonvanishingTestStatement.{u} := by
  intro F _ _ _ _ _ n _ _ ω hω γ₀ hreg hωγ μ _
  classical
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hG : Langlands.Topology.IsLocallyProfinite (GeneralLinear n F) :=
    Langlands.Topology.isLocallyProfinite_of_mathlib
  obtain ⟨M, hM, D⟩ := exists_normalizedOrdinaryProfiles F n μ
  let R : Set (GeneralLinear n F) := {g | IsRegularSemisimple g}
  let r : R := ⟨γ₀, hreg⟩
  obtain ⟨c, hc⟩ := exists_ordinaryRegularOrbitalChart r
  have hωc := c.weight_trivial_of_chartPoint ω r hc hωγ
  obtain ⟨K, hKc, hKcl, hγK, hKV⟩ := exists_isCompact_isClopen_subset c.isOpen hc
  let P := Hecke.TestFunction.characteristic hKcl hKc
  have hPsupp : Function.support P ⊆ Set.range (fun g : R => coefficients g.val) := by
    rw [Hecke.TestFunction.support_characteristic]
    intro x hx
    exact ⟨c.representative ⟨x, hKV hx⟩, c.representative_parameter ⟨x, hKV hx⟩⟩
  obtain ⟨f, hf, hP⟩ := D.exists_test hG continuous_id P hPsupp
  let φ := c.modifyTest ω hωc D.isOpen D.continuous hω hKcl hKV Inv.inv f hf
  have hφ : IsRegularSupported ⇑φ :=
    fun g hg => c.support_modifyTest ω hωc D.isOpen D.continuous hω hKcl hKV Inv.inv f hf hg
  let t : c.parameters := ⟨coefficients r.val, hc⟩
  have hsection : normalizedWeightedIntegral M ω φ (c.representative t) = 1 := by
    rw [normalizedWeightedIntegral_of_trivial ω _ _ (c.weight_trivial_representative ω hωc t)]
    change weightedOrbitalIntegral ω (c.representative t).val
      (c.weight_trivial_representative ω hωc t) (M.quotient (c.representative t))
      (c.modifyTest ω hωc D.isOpen D.continuous hω hKcl hKV Inv.inv f hf) = _
    rw [c.twistedOrbitalIntegral_representative ω hωc D.isOpen D.continuous hω hKcl hKV f hf t hγK,
      hP (c.representative t), c.representative_parameter]
    have htK : t.val ∈ K := hγK
    simp [P, Hecke.TestFunction.characteristic_apply, htK]
  have hne : weightedOrbitalIntegral ω γ₀ hωγ (M.quotient r) ⇑φ ≠ 0 := by
    have heq := c.normalizedWeightedIntegral_eq hM ω hωc (φ : GeneralLinear n F → ℂ) r hc hωγ
    change normalizedWeightedIntegral M ω φ r =
      (c.conjugatorCharacter ω hωc ⟨r, hc⟩)⁻¹ *
        normalizedWeightedIntegral M ω φ (c.representative t) at heq
    rw [normalizedWeightedIntegral_of_trivial ω _ r hωγ, hsection, mul_one] at heq
    obtain ⟨x, hx⟩ := c.exists_chart_mk r hc
    change weightedOrbitalIntegral ω r.val hωγ (M.quotient r) ⇑φ ≠ 0
    rw [heq, ← hx, c.conjugatorCharacter_chart_mk]
    exact inv_ne_zero (Circle.coe_ne_zero (ω x))
  have := M.haar r
  have := M.rightInvariant r
  exact ⟨φ, hφ, exists_isOpen_weightedOrbitalIntegral_ne_zero ω hω φ hreg hωγ μ
    (M.centralizer r) (M.quotient r) (M.compatible r) hne⟩

end Langlands.BaseChange
