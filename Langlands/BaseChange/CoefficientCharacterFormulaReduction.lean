import Langlands.BaseChange.CharacterLocalIntegrabilityStatement
import Langlands.BaseChange.CoefficientCharacterAveraging
import Langlands.BaseChange.CoefficientTraceSchur
import Langlands.BaseChange.SquareIntegrableCoefficientCharacterFormulaStatement
import Langlands.BaseChange.SquareIntegrableCoefficientProductAbsoluteConvergenceStatement

/-! # From the character density and absolute convergence to the coefficient trace -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarishChandraSchwartz JacquetLanglands

section FormalDegree

universe u uV uW

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

local notation "G" => GeneralLinear n F
local notation "Q" => G ⧸ Subgroup.center G

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open Classical in
/-- The full quotient character integral of a conjugate square-integrable coefficient,
when absolutely convergent, has the value given by Schur orthogonality for the formal
degree of `π` with respect to the given quotient Haar measure. -/
theorem integral_characterCoefficientProduct_eq_formalDegree (hn : 0 < n) :
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure Q) [μ.IsHaarMeasure]
      (ρ : Representation ℂ G V) (π : Representation ℂ G W)
      (hρ : IsSquareIntegrable ρ), IsSquareIntegrable π → ρ.IsIrreducible → π.IsIrreducible →
      ∀ (cρ : UnitaryCentralCharacter ρ) (cπ : UnitaryCentralCharacter π)
        (hc : cρ.character = cπ.character) (Θ : G → ℂ),
        IsCharacterFunction ρ hρ.isAdmissible Θ →
        ∀ (hval : ∀ g : G, IsRegularSemisimple g →
            HasCharacterValue ρ hρ.isAdmissible g (Θ g))
          (d : ℝ), IsCentralFormalDegree μ π d →
        ∀ (H : CompactOpenSubgroup G) (v : W), v ∈ fixedVectors π H.toSubgroup →
          ∀ (ℓ : SmoothDual π),
            Integrable (characterCoefficientProduct cρ cπ hc Θ hval v ℓ) μ →
            (∫ q, characterCoefficientProduct cρ cπ hc Θ hval v ℓ q ∂μ) =
              if Nonempty (ρ.Equiv π) then (d : ℂ)⁻¹ * star (ℓ.val v) else 0 := by
  intro μ _ ρ π hρ hπ hirρ hirπ cρ cπ hc Θ hΘ hval d hd H v hv ℓ hInt
  obtain ⟨T, hT, -, hTval⟩ := exists_integral_traceCoefficient_mul_star_coefficient
    μ ρ π hρ hπ hirρ hirπ cρ cπ hc d hd H v hv ℓ
  rw [← hTval]
  exact integral_character_mul_star_coefficient_eq_integral_traceCoefficient F n hn
    hρ.isAdmissible hΘ.regularCharacterExtension ℓ H hv μ _ T
    (characterCoefficientProduct_mk cρ cπ hc Θ hval v ℓ) hInt hT

end FormalDegree

/-- The quotient character formula follows from ordinary character densities with regular
local values and absolute integrability of their products with conjugate coefficients. -/
def SquareIntegrableCoefficientCharacterFormulaReductionStatement.{u, uV} : Prop :=
  CharacterLocalIntegrabilityStatement.{u, uV} →
    SquareIntegrableCoefficientProductAbsoluteConvergenceStatement.{u, uV, uV} →
      SquareIntegrableCoefficientCharacterFormulaStatement.{u, uV}

theorem squareIntegrableCoefficientCharacterFormulaReduction.{u, uV} :
    SquareIntegrableCoefficientCharacterFormulaReductionStatement.{u, uV} := by
  classical
  intro hlocal hproduct F _ _ _ _ _ n hn G Z V _ _ ρ hρ hirρ
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  obtain ⟨Θ, hΘ, hloc⟩ := hlocal F n ρ hρ.isAdmissible hirρ
  have hval (g : G) (hg : IsRegularSemisimple g) :
      HasCharacterValue ρ hρ.isAdmissible g (Θ g) :=
    hΘ.hasCharacterValue (hloc g hg)
  refine ⟨regularCharacterExtension Θ, ?_, ?_⟩
  · intro g hg
    rw [regularCharacterExtension,
      Set.indicator_of_mem (s := {g : GeneralLinear n F | IsRegularSemisimple g}) hg]
    exact hval g hg
  · intro μ _ W _ _ π hπ hirπ cρ cπ hc v ℓ
    let : MeasurableSpace (G ⧸ Subgroup.center G) := centralQuotientMeasurableSpace F n
    let Ψ := characterCoefficientProduct cρ cπ hc Θ hval v ℓ
    have hΨ := characterCoefficientProduct_mk cρ cπ hc Θ hval v ℓ
    have hmeas : Measurable Ψ :=
      measurable_characterCoefficientProduct cρ cπ hc hπ.isAdmissible.1 Θ hval v ℓ
    have hInt : Integrable Ψ μ := ⟨hmeas.aestronglyMeasurable,
      hproduct F n hn μ ρ π hρ hπ hirρ hirπ cρ cπ hc Θ hΘ hval v ℓ⟩
    refine ⟨Ψ, hΨ, hInt, ?_⟩
    intro H hv T hT
    exact integral_character_mul_star_coefficient_eq_integral_traceCoefficient F n hn
      hρ.isAdmissible hΘ.regularCharacterExtension ℓ H hv μ Ψ T hΨ hInt hT

end Langlands.BaseChange
