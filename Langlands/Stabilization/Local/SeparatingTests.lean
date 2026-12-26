import Langlands.Stabilization.Local.BlockTest
import Langlands.Stabilization.Local.FiniteIsolation

/-! # Assembling the separating tests for MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.SeparatingTests

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey FiniteEpsilon FiniteEpsilon.Family SharpConstant
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- Open region witnessing regular support and the avoidance needed for
relative cuspidality. -/
structure Region (S : Family R V) (i : ↥V) where
  U : Set (rationalPoints (S.A i).ambient.X.G)
  opened : IsOpen U
  away : ∀ x ∈ U, (S.B i).P.value x ∉ Twisted.exceptional (S.A i).t (S.B i).P.value
  regular : ∀ x ∈ U, ∃ Z : SemisimpleModel (S.A i).ambient.X.α x,
    IsTorus (identityComponent Z.Z)
  avoid : ∀ {N : SourceSpace (FiniteCompletion F i.val)} (B : SourceLevi (S.A i).ambient.X N),
    (¬ ∃ g, ∀ m, (rationalTwist (S.A i).ambient.X.α).conj g ((S.A i).L.L.chart.j m) ∈
      Set.range B.L.chart.j) → ∀ r : B.L.regular, ∀ g,
        (rationalTwist (S.A i).ambient.X.α).conj g (B.L.ambient r).val ∉ U

/-- Compare the two transferred constant terms on the same ambient quotient,
allowing the fixed nonzero scalar of an auxiliary normalization. -/
def ReadsRow (i : ↥V) {Z : LocalFamily.{0,0} (FiniteCompletion F i.val)}
    (L : SourceLevi (S.A i).ambient.X Z.X) (r : S.Point) (j : Z.RowIndex) : Prop :=
  ∃ a : ℂˣ, ∀ y, auxiliaryValue ((S.C i).E.levi (r.e i)).pair (r.p i)
    ((S.A i).L.constant S.laws y) = (a : ℂ) * BlockTest.eval (Z := Z) (L.constant S.laws y) j

/-- At a separating place the indicated competitors are other rows of the
block or have rational ambient orbits disjoint from it. -/
def Block (d : S.Point) (K : Set S.Point) (i : ↥V) : Prop :=
  ∃ (W : Region S i) (Z : LocalFamily.{0,0} (FiniteCompletion F i.val))
    (L : SourceLevi (S.A i).ambient.X Z.X) (B : Z.RegularBlock) (m : L.L.regular)
    (C : Finset Z.RowIndex) (j : ↥B.chosen),
    m.val.val ∈ Z.fiber B.base ∧ BlockTest.DisjointRows L B C ∧
    (∀ r ∈ (Z.representatives B.base).reps, L.L.chart.j r.val ∈ W.U) ∧
    ReadsRow (Z := Z) i L d j.val ∧
    ∀ r ∈ K, (∃ k : ↥B.chosen, k ≠ j ∧ ReadsRow (Z := Z) i L r k.val) ∨
      ∃ k ∈ C, ReadsRow (Z := Z) i L r k

/-- A common sharp projection preserves the distinguished entry, kills
all indicated competitors and preserves the allowed domain. -/
def Projection (d : S.Point) (K : Set S.Point) (i : ↥V) : Prop :=
  ∃ (U : SharpConstant.System (S.A i).ambient.X) (W : SharpConstant.System (S.A i).levi.X)
    (e : W.D.E) (ξ : Sharp.Extension (S.A i).ambient.X.α (S.A i).ambient.X.D.ω)
    (s : U.A.Representatives),
    Aligned (S.A i).L U W ∧ Lifts (S.A i).L U.A ∧
    Extends (S.A i).L ξ (W.P.omegaSharp e) ∧
    W.Reads ((S.C i).E.levi (d.e i)).pair e ∧
    (∀ y ∈ S.allowed i, U.project s ξ y ∈ S.allowed i) ∧
    ∀ r ∈ K, ∃ e', W.Reads ((S.C i).E.levi (r.e i)).pair e' ∧
      W.P.omegaSharp e' ≠ W.P.omegaSharp e

def Other (d : S.Point) (K : Set S.Point) (i : ↥V) : Prop :=
  IsClosed (Twisted.exceptional (S.A i).t (S.B i).P.value) ∧
  RegularMatch (S.B i).P (Twisted.exceptional (S.A i).t (S.B i).P.value)
    (S.A i).L ((S.C i).E.levi (d.e i)).pair (d.p i) ∧
  (K = ∅ ∨ Projection d K i)

/-- The places in `free` keep their inputs. At a place outside `free`,
`K` lists the rows required to vanish there. -/
def Sites (d : S.Point) (free : Set ↥V) (K : ↥V → Set S.Point) : Prop :=
  (∃ u v, u ≠ v ∧ u ∉ free ∧ v ∉ free ∧ Block d (K u) u ∧ Block d (K v) v) ∧
  ∀ i ∉ free, Block d (K i) i ∨ Other d (K i) i

def Values (d : S.Point) (free : Set ↥V) (K : ↥V → Set S.Point) (f : S.Test) : Prop :=
  Applicable S f ∧ ∀ i ∉ free, c d i (f i) = 1 ∧ ∀ r ∈ K i, c r i (f i) = 0

/-- A support bound on the finite expansion, with two places for each
competing term, and the vanishing identity restricted to the specified tests. -/
def Isolates (T : Expansion S) (x : T.J) (i : ↥V) (g : S.allowed i)
    (K : ↥V → Set S.Point) : Prop :=
  x ∈ T.terms ∧ T.a x ≠ 0 ∧ Sites (T.row x) {i} K ∧
  (∀ y ∈ T.terms, y ≠ x → ∃ u v, u ≠ v ∧ u ≠ i ∧ v ≠ i ∧
    T.row y ∈ K u ∧ T.row y ∈ K v) ∧
  ∀ f : S.Test, f i = g → Values (T.row x) {i} K f → T.sum f = 0

def Statement : Prop :=
  BlockTest.Statement.{0} → Prescribe.{0} → SharpConstant.Statement →
  SharpProjectionStatement.{0,0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V),
    (∀ (d : S.Point) (free : Set ↥V) (K : ↥V → Set S.Point), Sites d free K →
      ∀ g : S.Test, ∃ f : S.Test, (∀ i ∈ free, f i = g i) ∧ Values d free K f) ∧
    ∀ (i : ↥V) (e : (S.C i).E.Idx) (p : ((S.C i).E.levi e).pair.N.rows ((S.C i).E.levi e).Y.E),
      (∀ g : S.allowed i, ∃ (T : Expansion S) (x : T.J) (K : ↥V → Set S.Point),
        Isolates T x i g K ∧ ∃ h : (T.row x).e i = e, h ▸ (T.row x).p i = p) →
      p ∈ reached S i e

end Langlands.Stabilization.Local.SeparatingTests
