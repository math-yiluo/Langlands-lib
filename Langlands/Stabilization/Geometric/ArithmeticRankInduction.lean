import Langlands.Stabilization.Geometric.IntervalRankRestriction
import Langlands.Stabilization.Geometric.BoundedCentralOrigins
import Langlands.Stabilization.Geometric.GlobalExtensionRows

/-! # Geometric comparison with descent under the global induction hypothesis -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

universe s z

namespace Langlands.Stabilization.Geometric.CoefficientSystem.Resolved

open Langlands.Stabilization.Geometric.Descent

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {M : CoefficientSystem.{0,0,0,0} F} (X : M.Resolved)
    (hl : UnipotentRawLiftsStatement.{0,0,0,0,0})
    (hr : UnipotentRestrictionStatement.{0,0,0,0,0,0})

/-- The action, raw coefficients and intervals are fixed across the
induction. Only the inputs used for a case may appeal to smaller groups. -/
structure InductiveData where
  central : M.CentralActions
  inputs : ∀ A ∈ X.cases, InductionHypothesis A.G (EllipticCase.toCoefficientCase ⁻¹' X.cases) →
    RationalCaseInputs A
  finite : ∀ A ∈ X.cases, InductionHypothesis A.G (EllipticCase.toCoefficientCase ⁻¹' X.cases) →
    (∃ q : FinitePlace F, Sum.inr q ∈ A.V) → X.FiniteExpansions.{0,0,0,0,s,z} A
  raw : X.RawFamilies
  intervals : raw.RegularIntervals hl hr

namespace InductiveData

variable {X hl hr} (T : X.InductiveData.{s,z} hl hr) (n : ℕ)
    (ih : ∀ B ∈ (X.throughRank n).cases,
      InductionHypothesis B.G (EllipticCase.toCoefficientCase ⁻¹' X.cases))

def shifts {A} (ha : A ∈ (X.throughRank n).cases) :
    (X.throughRank n).ShiftInputs (T.central.throughRank n).shifts ha :=
  (rationalCaseInputs (T.central.throughRank n)
    (fun B hb => T.inputs B (X.mem_throughRank.mp hb).1 (ih B hb)) ha).shifts

def expansion {A} (ha : A ∈ (X.throughRank n).cases)
    (hq : ∃ q : FinitePlace F, Sum.inr q ∈ A.V) :
    (X.throughRank n).FiniteExpansions.{0,0,0,0,s,z} A :=
  (T.finite A (X.mem_throughRank.mp ha).1 (ih A ha) hq).throughRank (X.mem_throughRank.mp ha).2

def family :=
  (T.intervals.throughRank n).family (shiftRealization (T.shifts n ih) (T.expansion n ih))

variable {n}

theorem bounded (hs : M.Inputs) (hc : ConjugacyMeasureStatement.{0})
    (hm : UnipotentInducedMeasureStatement.{0,0,0,0,0})
    (hint : UnipotentInterpolationStatement.{0,0,0})
    (hrows : (T.family n ih).GlobalRows unipotentInduction) :
    ∀ A ∈ (X.throughRank n).cases, A.C.UnipotentComparison ∧ A.C.EllipticComparison := by
  have h := (T.intervals.throughRank n).simultaneous_of_shifts (T.shifts n ih)
    (T.expansion n ih) hc hm hint
    ((T.family n ih).classes_of_globalRows unipotentInduction hc hrows) (hs.throughRank n)
  rintro _ ⟨i,rfl⟩
  exact h.2 _ (X.throughRank n).solves i

/-- No group is required to satisfy its own elliptic comparison in the
premises of the simultaneous comparison. -/
theorem simultaneous (hs : M.Inputs) (hc : ConjugacyMeasureStatement.{0})
    (hm : UnipotentInducedMeasureStatement.{0,0,0,0,0})
    (hint : UnipotentInterpolationStatement.{0,0,0})
    (hrows : ∀ n ih, (T.family n ih).GlobalRows unipotentInduction) :
    (∃! b, M.IsSolution b) ∧ ∀ b, M.IsSolution b → ∀ i : ↥M.settings,
      (M.families i (b i)).UnipotentComparison ∧ (M.families i (b i)).EllipticComparison := by
  have hu := ((coefficientInduction M).2 hs).1
  refine ⟨hu,?_⟩
  intro b hb i
  obtain rfl := hu.unique hb X.solves
  exact X.comparison_by_rank (fun k h => T.bounded h hs hc hm hint (hrows k h))
    (A := M.problem i (X.b i)) ⟨i,rfl⟩

end InductiveData
end Langlands.Stabilization.Geometric.CoefficientSystem.Resolved
