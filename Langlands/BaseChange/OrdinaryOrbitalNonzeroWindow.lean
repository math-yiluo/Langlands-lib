import Langlands.BaseChange.OrdinaryRegularProfileRestriction
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Open nonvanishing for ordinary regular orbital integrals -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.HarmonicAnalysis Langlands.JacquetLanglands
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

/-- A regularly supported Schwartz–Bruhat function with a nonzero orbital integral
at a regular point has nonzero orbital integrals on an open neighborhood for all
compatible Haar and quotient measures. -/
def OrdinaryOrbitalNonzeroWindowStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ)
    [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
    (f : SchwartzBruhat (GeneralLinear n K))
    (_ : Function.support f ⊆ {g | IsRegularSemisimple g})
    (γ₀ : GeneralLinear n K) (_ : IsRegularSemisimple γ₀)
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure]
    (μ₀ : Measure (glCentralizer γ₀)) [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant]
    (ν₀ : Measure (LeftQuotient (glCentralizer γ₀))),
    IsCompatible (glCentralizer γ₀) μ μ₀ ν₀ → orbitalIntegral γ₀ ν₀ f ≠ 0 →
    ∃ U : Set (GeneralLinear n K), IsOpen U ∧ γ₀ ∈ U ∧
      ∀ γ ∈ U, IsRegularSemisimple γ ∧
        ∀ (μ' : Measure (GeneralLinear n K)) [μ'.IsHaarMeasure]
          (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (νγ : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ' μγ νγ → orbitalIntegral γ νγ f ≠ 0

theorem ordinaryOrbital_nonzeroWindow : OrdinaryOrbitalNonzeroWindowStatement.{u} := by
  intro K _ _ _ _ _ n _ _ f hf γ₀ hγ₀ μ _ μ₀ _ _ ν₀ hν₀ hne
  let : T2Space (GeneralLinear n K) := LocalFieldTopology.generalLinear_t2Space K n
  let : LocallyCompactSpace (GeneralLinear n K) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace K n
  let : SecondCountableTopology (GeneralLinear n K) :=
    LocalFieldTopology.generalLinear_secondCountableTopology K n
  obtain ⟨M, -, D⟩ := exists_normalizedOrdinaryProfiles K n μ
  let r₀ : {g : GeneralLinear n K // IsRegularSemisimple g} := ⟨γ₀, hγ₀⟩
  have hr₀ : orbitalIntegral γ₀ (M.quotient r₀) f ≠ 0 := by
    let μr : Measure (glCentralizer γ₀) := M.centralizer r₀
    let : μr.IsHaarMeasure := M.haar r₀
    let : μr.IsMulRightInvariant := M.rightInvariant r₀
    have hprofile : IsCompatible (glCentralizer γ₀) μ μr (M.quotient r₀) :=
      M.compatible r₀
    exact fun hz => hne (orbitalIntegral_eq_zero_of_compatible hprofile hν₀ hz)
  obtain ⟨V, hVo, hr₀V, hV⟩ := (D.locallyConstant f hf).exists_open r₀
  refine ⟨Subtype.val '' V, D.isOpen.isOpenMap_subtype_val _ hVo, ⟨r₀, hr₀V, rfl⟩, ?_⟩
  rintro γ ⟨r, hrV, rfl⟩
  refine ⟨r.property, ?_⟩
  intro μ' _ μγ _ _ νγ hνγ hz
  let μr : Measure (glCentralizer (r : GeneralLinear n K)) := M.centralizer r
  let : μr.IsHaarMeasure := M.haar r
  let : μr.IsMulRightInvariant := M.rightInvariant r
  let c : ℝ≥0 := Measure.haarScalarFactor μ' μ
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ' μ).ne'
  have hscale : μ' = c • μ := Measure.isMulLeftInvariant_eq_smul μ' μ
  have hprofile : IsCompatible (glCentralizer (r : GeneralLinear n K)) μ μr (M.quotient r) :=
    M.compatible r
  have hscaled :
      IsCompatible (glCentralizer (r : GeneralLinear n K)) μ' μr (c • M.quotient r) := by
    rw [hscale]
    exact hprofile.smul_ambient hc
  have heq := orbitalIntegral_eq_zero_of_compatible hνγ hscaled hz
  rw [orbitalIntegral, twistedOrbitalIntegral_smul_measure, hV r hrV] at heq
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc
  exact hr₀ ((smul_eq_zero.mp heq).resolve_left hc')

end Langlands.BaseChange
