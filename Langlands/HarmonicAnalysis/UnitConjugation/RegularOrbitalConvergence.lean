import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerStructure
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableOrbitalPoint
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect

/-! # Absolute convergence on regular conjugacy orbits -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory Polynomial QuotientIntegration Set _root_.Topology

universe u v

private theorem exists_separable_annihilator (F : Type u) [Field F] [CharZero F]
    (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    (x : A) (hx : x ∈ regularSet F A) : ∃ p : F[X], p.Separable ∧ aeval x p = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨1, separable_one, Subsingleton.elim _ _⟩
  let C := Subalgebra.centralizer F ({x} : Set A)
  let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
  have : IsReduced C := (regularCentralizerStructure F A x hx).2.2.2
  let p := minpoly F xC
  have hp : p ≠ 0 := (minpoly.monic (IsIntegral.of_finite F xC)).ne_zero
  have hsep : p.Separable := PerfectField.separable_iff_squarefree.mpr
    ((isRadical_iff_squarefree_of_ne_zero hp).mp (minpoly.isRadical F xC))
  refine ⟨p, hsep, ?_⟩
  change aeval (C.val xC) p = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

variable {F : Type u} [Field F] [CharZero F] [TopologicalSpace F]
  [IsTopologicalDivisionRing F] [T2Space F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsModuleTopology F A]

/-- A regular orbit is closed and carries the topology of its stabilizer quotient. -/
theorem isClosedEmbedding_orbitalPoint_of_regular (x : A) (hx : x ∈ regularSet F A) :
    IsClosedEmbedding (orbitalPoint x) := by
  have : T2Space A := (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.t2Space
  have : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  have : IsOpenUnits A := ⟨BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F)⟩
  obtain ⟨p, hp, hpx⟩ := exists_separable_annihilator F A x hx
  exact isClosedEmbedding_orbitalPoint_of_separable p hp x hpx

/-- Regular orbital integrals converge absolutely for measures finite on compact
sets of the stabilizer quotient. -/
def RegularOrbitalConvergenceStatement
    {F : Type u} [Field F] [CharZero F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
    [TopologicalSpace A] [IsModuleTopology F A] : Prop :=
  ∀ (x : A), x ∈ regularSet F A →
    let Q := LeftQuotient (conjugationCentralizer x)
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [IsFiniteMeasureOnCompacts ν],
      OrbitalIntegralConverges x ν

theorem regularOrbitalConvergence : RegularOrbitalConvergenceStatement (F := F) (A := A) := by
  intro x hx
  dsimp only
  intro _ _ ν _ f
  have hΩ := isClosedEmbedding_orbitalPoint_of_regular (F := F) x hx
  have : T2Space A := (finiteDimensionalCoordinates F A).toHomeomorph.isEmbedding.t2Space
  have : T2Space (LeftQuotient (conjugationCentralizer x)) := hΩ.isEmbedding.t2Space
  rw [orbitalIntegrand_eq_comp_orbitalPoint]
  apply (f.continuous.comp hΩ.continuous).integrable_of_hasCompactSupport
  refine HasCompactSupport.of_support_subset_isCompact
    (hΩ.isCompact_preimage f.hasCompactSupport) ?_
  exact fun q hq => subset_tsupport (f : A → ℂ) hq

end Langlands.HarmonicAnalysis.UnitConjugation
