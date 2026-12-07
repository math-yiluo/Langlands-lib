import Langlands.BaseChange.OrdinaryOrbitalNonzeroWindow
import Langlands.BaseChange.SigmaLiftCharacterIdentity.Localization

/-! # Ordinary orbital integrals near regular elements

A clopen cut in characteristic polynomial coordinates reduces an arbitrary Schwartz–Bruhat
function to a regularly supported one without changing its orbital integrands in a
neighborhood of a fixed regular semisimple element.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

/-- At a regular semisimple element the ordinary orbital integrand of any Schwartz–Bruhat
function is integrable. If its integral is nonzero, the orbital integrals stay nonzero in
a regular open neighborhood for every compatible choice of Haar and quotient measures. -/
def OrdinaryOrbitalRegularNeighborhoodStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (f : SchwartzBruhat (GeneralLinear n F))
    (γ₀ : GeneralLinear n F), IsRegularSemisimple γ₀ →
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (μ₀ : Measure (glCentralizer γ₀)) [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant]
      (ν₀ : Measure (LeftQuotient (glCentralizer γ₀))),
      IsCompatible (glCentralizer γ₀) μ μ₀ ν₀ →
      Integrable (twistedOrbitFunction (MonoidHom.id _) γ₀ ⇑f) ν₀ ∧
      (orbitalIntegral γ₀ ν₀ ⇑f ≠ 0 →
        ∃ U : Set (GeneralLinear n F), IsOpen U ∧ γ₀ ∈ U ∧
          ∀ γ ∈ U, IsRegularSemisimple γ ∧
            ∀ (μ' : Measure (GeneralLinear n F)) [μ'.IsHaarMeasure]
              (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
              (νγ : Measure (LeftQuotient (glCentralizer γ))),
              IsCompatible (glCentralizer γ) μ' μγ νγ → orbitalIntegral γ νγ ⇑f ≠ 0)

/-- Apply the regular orbital profiles to a cutoff which is identically one along all
conjugacy classes whose characteristic coefficients lie in a chosen clopen neighborhood. -/
theorem ordinaryOrbitalRegularNeighborhood : OrdinaryOrbitalRegularNeighborhoodStatement.{u} := by
  intro F _ _ _ _ _ n _ _ f γ₀ hreg μ _ μ₀ _ _ ν₀ hν₀
  classical
  let _ := LocalFieldTopology.t2Space F
  let _ := LocalFieldTopology.totallyDisconnectedSpace F
  let _ := LocalFieldTopology.generalLinear_t2Space F n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let _ := LocalFieldTopology.generalLinear_secondCountableTopology F n
  obtain ⟨B, hB, hγ₀B, hsep⟩ :=
    exists_isClopen_mem_of_isOpen (isOpen_separable_polynomialOfCoefficients (F := F) n)
      ((isRegularSemisimple_iff_separable_coefficients γ₀).mp hreg)
  let f' := ConcordanceLocalization.cutoff (hB.preimage continuous_coefficients) f
  have hf' : Function.support f' ⊆ {g | IsRegularSemisimple g} := by
    rw [ConcordanceLocalization.support_cutoff]
    exact fun γ hγ => (isRegularSemisimple_iff_separable_coefficients γ).mpr (hsep hγ.2)
  have horbit (γ : GeneralLinear n F) (hγ : coefficients γ ∈ B) :
      twistedOrbitFunction (MonoidHom.id _) γ ⇑f' =
        twistedOrbitFunction (MonoidHom.id _) γ ⇑f := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [twistedOrbitFunction_mk, twistedOrbitFunction_mk]
      change f' (x⁻¹ * γ * x) = f (x⁻¹ * γ * x)
      rw [ConcordanceLocalization.cutoff_apply, ite_eq_left]
      simpa only [Set.mem_preimage, coefficients_conj] using hγ
  have hclosed := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear n F)) continuous_id γ₀
  let _ : LocallyCompactSpace (glCentralizer γ₀) := hclosed.locallyCompactSpace
  let _ : SecondCountableTopology (glCentralizer γ₀) :=
    IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨M, -, D⟩ := exists_normalizedOrdinaryProfiles F n μ
  let r₀ : {g : GeneralLinear n F | IsRegularSemisimple g} := ⟨γ₀, hreg⟩
  let μr : Measure (glCentralizer γ₀) := M.centralizer r₀
  let _ : μr.IsHaarMeasure := M.haar r₀
  let _ : μr.IsMulRightInvariant := M.rightInvariant r₀
  have hprofile : IsCompatible (glCentralizer γ₀) μ μr (M.quotient r₀) := M.compatible r₀
  have hscale : μr = Measure.haarScalarFactor μr μ₀ • μ₀ :=
    Measure.isMulLeftInvariant_eq_smul μr μ₀
  have hquot := hν₀.eq_smul_of_subgroup_smul hclosed hprofile hscale
  constructor
  · rw [← horbit γ₀ hγ₀B, hquot]
    exact (D.integrable r₀ f' hf').smul_measure ENNReal.coe_ne_top
  · intro hne
    have heq (γ : GeneralLinear n F) (hγ : coefficients γ ∈ B)
        (ν : Measure (LeftQuotient (glCentralizer γ))) :
        orbitalIntegral γ ν ⇑f' = orbitalIntegral γ ν ⇑f := by
      unfold orbitalIntegral twistedOrbitalIntegral
      rw [horbit γ hγ]
    obtain ⟨U, hU, hγ₀U, hOrb⟩ := ordinaryOrbital_nonzeroWindow F n f' hf' γ₀ hreg
      μ μ₀ ν₀ hν₀ (by rwa [heq γ₀ hγ₀B ν₀])
    refine ⟨U ∩ coefficients ⁻¹' B, hU.inter (hB.isOpen.preimage continuous_coefficients),
      ⟨hγ₀U, hγ₀B⟩, ?_⟩
    intro γ hγ
    refine ⟨(hOrb γ hγ.1).1, ?_⟩
    intro μ' _ μγ _ _ νγ hνγ
    rw [← heq γ hγ.2 νγ]
    exact (hOrb γ hγ.1).2 μ' μγ νγ hνγ

end Langlands.BaseChange
