import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Global.LeftCosetWeilMeasure

noncomputable section

open MeasureTheory Set Langlands.QuotientIntegration
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace H] [PolishSpace H]
  (Γ : Subgroup H) (hΓ : IsDiscrete (Γ : Set H)) (μ : Measure H) [μ.IsHaarMeasure]

/-- A left fundamental domain of measure one for a discrete subgroup. -/
def HasUnitFundamentalDomain (Γ : Subgroup H) (μ : Measure H) : Prop :=
  ∃ D : Set H, IsFundamentalDomain Γ D μ ∧ μ D = 1

include hΓ in
omit [LocallyCompactSpace H] in
theorem measure_fundamentalDomain_eq_one (h : HasUnitFundamentalDomain Γ μ) :
    μ (fundamentalDomain Γ hΓ) = 1 := by
  let := countable_of_isDiscrete Γ hΓ
  obtain ⟨D, hD, hmass⟩ := h
  exact ((isFundamentalDomain Γ hΓ μ).measure_eq hD).trans hmass

omit [LocallyCompactSpace H] in
include hΓ in
theorem hasUnitFundamentalDomain_iff_discreteQuotientMeasure :
    HasUnitFundamentalDomain Γ μ ↔ discreteQuotientMeasure Γ hΓ μ univ = 1 := by
  rw [discreteQuotientMeasure, quotientMeasure_univ]
  exact ⟨measure_fundamentalDomain_eq_one Γ hΓ μ,
    fun hm => ⟨_, isFundamentalDomain Γ hΓ μ, hm⟩⟩

include hΓ in
/-- A unit fundamental domain forces right invariance of left Haar. -/
theorem isMulRightInvariant_of_unitFundamentalDomain (h : HasUnitFundamentalDomain Γ μ) :
    μ.IsMulRightInvariant := by
  let := countable_of_isDiscrete Γ hΓ
  let D := fundamentalDomain Γ hΓ
  have hD : MeasurableSet D := measurableSet_fundamentalDomain Γ hΓ
  have hmass : μ D = 1 := measure_fundamentalDomain_eq_one Γ hΓ μ h
  constructor
  intro g
  have hpre : IsFundamentalDomain Γ ((· * g) ⁻¹' D) μ := by
    refine IsFundamentalDomain.mk' (hD.preimage (measurable_mul_const g)).nullMeasurableSet ?_
    intro x
    change ∃! γ : Γ, (γ : H) * x * g ∈ D
    simp only [mul_assoc]
    exact fundamentalDomain_unique Γ hΓ (x * g)
  have heq : μ.map (· * g) D = 1 := by
    rw [Measure.map_apply (measurable_mul_const g) hD,
      hpre.measure_eq (isFundamentalDomain Γ hΓ μ)]
    exact hmass
  rw [Langlands.ModularCharacter.map_mul_right_eq_smul μ g,
    Measure.coe_nnreal_smul_apply, hmass, mul_one] at heq
  rw [Langlands.ModularCharacter.map_mul_right_eq_smul μ g, ENNReal.coe_eq_one.mp heq, one_smul]

include hΓ in
/-- Unit mass of one domain supplies a compatible counting quotient of mass
one for any Borel presentation of the left quotient. -/
theorem exists_compatible_count_of_unitFundamentalDomain
    [m : MeasurableSpace (LeftQuotient Γ)] [bm : BorelSpace (LeftQuotient Γ)]
    (h : HasUnitFundamentalDomain Γ μ) :
    ∃ ζ : Measure (LeftQuotient Γ), IsCompatible Γ μ Measure.count ζ ∧ ζ univ = 1 := by
  let : μ.IsMulRightInvariant := isMulRightInvariant_of_unitFundamentalDomain Γ hΓ μ h
  have hB := discreteQuotientBorelSpace Γ hΓ
  have hm := bm.measurable_eq.trans hB.measurable_eq.symm
  subst m
  refine ⟨discreteQuotientMeasure Γ hΓ μ,
    discreteQuotientMeasure_isCompatible Γ hΓ μ (NeZero.ne _), ?_⟩
  rw [discreteQuotientMeasure, quotientMeasure_univ]
  exact measure_fundamentalDomain_eq_one Γ hΓ μ h

end Langlands.Global.LeftCosetSpace
