import Langlands.Endoscopy.GenericIntertwining.ChartReduction
import Langlands.Endoscopy.GenericIntertwining.CentralShift
import Langlands.Endoscopy.GenericIntertwining.PinningFactor
import Langlands.Endoscopy.GenericIntertwining.PairAssembly

/-! # From (S1′) on rank-one charts to the original pinned maximal integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.PairAssembly

open MeasureTheory InversionProduct SignedPermutation ClassicalTable InversionField
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureWeilDeligne
open Langlands.LocalFactor.NonabelianSystem

universe u v g b

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    (x : PairAssembly.{u,v} F E m) (d : Direction m)

/-- The actual graded ground-field Weil–Deligne pairs, before evaluating any
local factors. -/
def constituents : Root m → List (GradedPair.{u,v} F E)
  | .inl (p, b) => [PairExchange.first F E (x.pair p b)]
  | .inr i => [PairMaximal.first F E (x.block i),
      ⟨2, by decide, (x.block i).second.A, (x.block i).second.cont⟩]

def frobenius : Root m → GeometricFrobenius F E
  | .inl (p, b) => (x.pair p b).Φ
  | .inr i => (x.block i).Φ

theorem grades_eq (r : Root m) : x.grades r = (x.constituents r).map
    (GradedPair.grade F E x.e x.ε x.system x.ψ x.μ (x.frobenius r)) := by
  rcases r with ⟨p, b⟩ | i <;> rfl

def oppositeGrades (r : Root m) : List ShahidiGrade :=
  (x.constituents r).map (GradedPair.grade F E x.e x.ε x.system
    (oppositeCharacter F E x.ψ) (oppositeMeasure F E x.ψ x.μ) (x.frobenius r))

def oppositeLambda := conjugate F E x.e x.ε x.system x.ψ x.μ x.ν

def multiplier (r : Root m) (τ : weilSubgroup F E) : ℂˣ :=
  GradedPair.pinningFactor F E τ (x.constituents r) (x.line d r)

/-- In the original normalization the exchange already includes cancellation
of the induction factors. The second maximal grade has weight two. -/
theorem opposite_scalar (r : Root m) (τ : weilSubgroup F E)
    (hτ : reciprocityUnits F x.e E τ = -1) (z : ℂ) :
    (x.line d r).shahidi x.oppositeLambda (x.oppositeGrades r) (slope d r) z =
      (x.multiplier d r τ : ℂ) * (x.factors.table.step d r).coefficient z := by
  rw [← x.shahidi_eq d r z, x.grades_eq r]
  exact GradedPair.shahidi_opposite F E x.e x.ε x.system x.ψ x.μ x.ν (x.frobenius r)
    τ hτ (x.constituents r) (x.line d r) (slope d r) z

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {U : Subgroup G} {χ : U →* ℂˣ}
    {V : Type b} [AddCommGroup V] [Module ℂ V] {D P : Parabolic G} {w : Lift D P}
    (r : Root m) (z : ℂ) (X : w.Segment χ V)

/-- The two measures, actions and operators used in transferring the formula
from the opposite pinning. No coefficient equation is included. -/
structure ShiftData where
  c : CentralShift D
  τ : weilSubgroup F E
  lift : reciprocityUnits F x.e E τ = -1
  scalar : c.ActsBy X.π (x.multiplier d r τ)
  closed : IsClosed (D.M : Set G)
  J : (D.ind (c.conjugator.toLift.act X.π)).IntertwiningMap
    (P.ind ((c.shifted w).act (c.conjugator.toLift.act X.π)))
  shiftedSpace : MeasurableSpace (c.shifted w).domain
  shiftedBorel : @BorelSpace (c.shifted w).domain _ shiftedSpace
  originalSpace : MeasurableSpace w.domain
  originalBorel : @BorelSpace w.domain _ originalSpace
  η : @Measure (c.shifted w).domain shiftedSpace
  ξ : @Measure w.domain originalSpace
  measure : MeasurePreserving (c.conjugator.quotient w) η ξ
  original : X.Integral ξ
  shifted : (c.segment w X J).Integral η

variable {x d r X}

def ShiftData.segment (a : x.ShiftData d r X) : (a.c.shifted w).Segment χ V :=
  a.c.segment w X a.J

theorem ShiftData.transfer (a : x.ShiftData d r X)
    (h : a.segment.Coefficient ((x.line d r).shahidi x.oppositeLambda
      (x.oppositeGrades r) (slope d r) z)) :
    X.Coefficient ((x.factors.table.step d r).coefficient z) := by
  let := a.shiftedSpace
  let := a.shiftedBorel
  let := a.originalSpace
  let := a.originalBorel
  exact a.c.coefficient w a.scalar a.closed a.measure a.original a.shifted
    (x.opposite_scalar d r a.τ a.lift z) h

variable [SecondCountableTopology G] [MeasurableSpace G]

/-- A rank-one decomposition of the shifted integral. The comparisons are
on individual grades evaluated at this parameter. -/
def PinnedChart (x : PairAssembly.{u,u} F E m) (d : Direction m) (r : Root m)
    (z : ℂ) (X : w.Segment χ V) : Prop :=
  ∃ (a : x.ShiftData d r X) (l : List (ShahidiStep (InversionField F E))) (i : List ℕ+),
    ChartReduction F E x.e x.ε x.ψ x.μ x.ν χ (slope d r * z) (a.c.shifted w) a.segment l ∧
    (x.line d r).roots.Perm (l.flatMap fun b => b.line.roots) ∧
    i.Nodup ∧ (∀ b ∈ l.flatMap ShahidiStep.pieces, b.index ∈ i) ∧
    (ShahidiStep.grouped l i).map (fun b => b.eval (slope d r * z)) =
      (x.oppositeGrades r).map (fun b => b.eval (slope d r * z))

theorem PinnedChart.coefficient {x : PairAssembly.{u,u} F E m} {z : ℂ}
    (h : x.PinnedChart d r z X) : X.Coefficient ((x.factors.table.step d r).coefficient z) := by
  obtain ⟨a, l, i, hc, hr, hn, hi, hg⟩ := h
  apply a.transfer z
  have h' := hc.coefficient x.system (x.line d r) hr i hn hi (slope d r) z
  unfold ArthurLine.shahidi at h'
  rw [hg] at h'
  exact h'

end Langlands.Endoscopy.GenericIntertwining.PairAssembly
