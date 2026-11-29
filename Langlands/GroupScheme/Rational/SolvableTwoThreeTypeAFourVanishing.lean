import Langlands.Algebra.CentralSimple.OddPrimeReducedNorm
import Langlands.FieldTheory.SolvableTwoThreeClosure
import Langlands.GroupScheme.Rational.TypeAFourCocycleVanishingCriterion

/-! # Type A₄ cocycles over the solvable {2, 3} compositum -/

noncomputable section

universe u

open Langlands.FieldTheory
open Langlands.CentralSimple

namespace Langlands.GroupScheme

/-- Over the solvable `{2, 3}` compositum of a totally complex number field, every
simply connected absolutely almost-simple group of type `A₄` has trivial cocycles on
finite Galois covers. -/
def SolvableTwoThreeTypeAFourVanishingStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
    TypeAFourCocycleVanishing
      (solvableTwoThreeClosure : IntermediateField K (SeparableClosure K))

/-- Simply connected groups of type `A₄` have trivial cocycles over the solvable
`{2, 3}` compositum of a totally complex number field. -/
theorem typeAFourCocycleVanishing_solvableTwoThreeClosure
    (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K] :
    TypeAFourCocycleVanishing
      (solvableTwoThreeClosure : IntermediateField K (SeparableClosure K)) := by
  let C : IntermediateField K (SeparableClosure K) := solvableTwoThreeClosure
  let : Algebra.IsAlgebraic K C := inferInstance
  apply typeAFourCocycleVanishingCriterion C
  · intro E _ _ _ h
    have hle : Module.finrank C E ≤ 4 := h.le.trans (by decide)
    have h' : Module.finrank C E = 1 :=
      solvableTwoThreeClosure_finrank_eq_one_of_le_four K (SeparableClosure K) E hle
    exact (show (1 : ℕ) ≠ 2 by decide) (h'.symm.trans h)
  · intro A _ _ _ _ _ hA
    let B : CSA.{u, u} C :=
      { toAlgCat := AlgCat.of C A
        isCentral := inferInstance
        isSimple := inferInstance
        fin_dim := inferInstance }
    exact reducedNormUnits_surjective_of_odd_prime_of_totallyComplex (F := K) B
      (p := 5) (by decide) (by decide) hA

theorem solvableTwoThreeTypeAFourVanishing : SolvableTwoThreeTypeAFourVanishingStatement.{u} :=
  typeAFourCocycleVanishing_solvableTwoThreeClosure

end Langlands.GroupScheme
