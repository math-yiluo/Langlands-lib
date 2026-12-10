import Langlands.Representation.RealReductive.CartanZeroCoverParameter

/-! # The differential in compact Cartan occurrence -/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)} {η : R.rhoCover h P →* ℂˣ}
  {lam : h →ₗ[ℝ] ℂ}

variable (R h P) in
/-- The pointwise conclusion of compact Cartan occurrence for a prescribed character. -/
def HasCartanOccurrenceWitness (hI : R.IsInnerType) (μ : Measure R.zeroGroup)
    (η : R.rhoCover h P →* ℂˣ) : Prop :=
  ∃ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
    (Θ : R.zeroGroup → ℂ),
    (R.IsDiscreteSeriesModuloSplit μ χ δ ∨ R.IsNondegenerateLimitModuloSplit hI χ δ) ∧
    IsRegularCharacterFunction (R := R) δ χ μ Θ ∧
    (∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c) ∧
    ((∃ lam : h →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential h P η lam ∧
        R.IsRegularParameter h lam) → R.IsDiscreteSeriesModuloSplit μ χ δ) ∧
    ((∃ lam : h →ₗ[ℝ] ℂ, R.IsRhoCoverDifferential h P η lam ∧
        ¬ R.IsRegularParameter h lam) → R.IsNondegenerateLimitModuloSplit hI χ δ)

open Classical in
/-- Occurrence witnesses for the two cases of one differential give the occurrence conclusion
with its regularity implications quantified over all differentials. -/
theorem exists_cartanOccurrence_of_differential_cases (hI : R.IsInnerType)
    (hh : R.IsCartanSubalgebra h) (μ : Measure R.zeroGroup)
    (hLam : R.IsRhoCoverDifferential h P η lam)
    (hRegular : R.IsRegularParameter h lam →
      ∃ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
        (Θ : R.zeroGroup → ℂ),
        R.IsDiscreteSeriesModuloSplit μ χ δ ∧ IsRegularCharacterFunction (R := R) δ χ μ Θ ∧
          ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c)
    (hSingular : (¬ R.IsRegularParameter h lam) →
      ∃ (δ : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ)
        (Θ : R.zeroGroup → ℂ),
        R.IsNondegenerateLimitModuloSplit hI χ δ ∧ IsRegularCharacterFunction (R := R) δ χ μ Θ ∧
          ∃ c : ℂ, c ≠ 0 ∧ R.IsRhoCoverCoefficient h P Θ η c) :
    R.HasCartanOccurrenceWitness.{u, v, w} h P hI μ η := by
  by_cases hReg : R.IsRegularParameter h lam
  · obtain ⟨δ, χ, Θ, hδ, hΘ, hCoeff⟩ := hRegular hReg
    refine ⟨δ, χ, Θ, Or.inl hδ, hΘ, hCoeff, fun _ => hδ, ?_⟩
    rintro ⟨lam', hLam', hSing⟩
    exact (hSing ((R.isRegularParameter_iff_of_isRhoCoverDifferential hh hLam hLam').mp hReg)).elim
  · obtain ⟨δ, χ, Θ, hδ, hΘ, hCoeff⟩ := hSingular hReg
    refine ⟨δ, χ, Θ, Or.inr hδ, hΘ, hCoeff, ?_, fun _ => hδ⟩
    rintro ⟨lam', hLam', hReg'⟩
    exact (hReg ((R.isRegularParameter_iff_of_isRhoCoverDifferential hh hLam hLam').mpr hReg')).elim

end Langlands.RealReductive.RealReductiveGroup
