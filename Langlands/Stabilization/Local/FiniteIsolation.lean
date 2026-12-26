import Langlands.Stabilization.Local.FiniteEpsilon
import Langlands.Stabilization.Local.SharpConstant

/-! # Two separating places and the kernel implication of MW X.7.7 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.Stabilization.Local.FiniteEpsilon

open Langlands.Global GroupScheme Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open AdelicInduction Weighted PadicKey Family SharpConstant
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
  {D : AdelicTwist F G} {E : AdelicTwist F M}
  {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} {S : Family R V}

/-- The local constant terms required to vanish by relative cuspidality. -/
def CuspidalAt (S : Family R V) (f : S.Test) (i : ↥V) : Prop :=
  ∀ {N : SourceSpace (FiniteCompletion F i.val)} (B : SourceLevi (S.A i).ambient.X N),
    (¬ ∃ g, ∀ m, (rationalTwist (S.A i).ambient.X.α).conj g ((S.A i).L.L.chart.j m) ∈
      Set.range B.L.chart.j) → B.constant S.laws (f i).val = 0

/-- The case where the support and cuspidality places of X.7.2 are finite. -/
def Applicable (S : Family R V) (f : S.Test) : Prop :=
  (∃ i : ↥V, ∃ g : HarmonicAnalysis.SchwartzBruhat (rationalPoints (S.A i).ambient.X.G),
    (S.A i).ambient.X.tests.classOf g = (f i).val ∧
    ∀ x ∈ Function.support g, ∃ Z : SemisimpleModel (S.A i).ambient.X.α x,
      IsTorus (identityComponent Z.Z)) ∧
  ∃ i j, i ≠ j ∧ CuspidalAt S f i ∧ CuspidalAt S f j

/-- A projection for the desired entry and a competing entry with different
Levi sharp character in the same simultaneous transfer. -/
def Mismatch (d r : S.Point) (f : S.Test) (i : ↥V) : Prop :=
  ∃ (U : SharpConstant.System (S.A i).ambient.X) (W : SharpConstant.System (S.A i).levi.X)
    (e e' : W.D.E) (ξ : Sharp.Extension (S.A i).ambient.X.α (S.A i).ambient.X.D.ω)
    (s : U.A.Representatives) (g : (S.A i).ambient.X.tests.Q),
    Aligned (S.A i).L U W ∧ Lifts (S.A i).L U.A ∧
    Extends (S.A i).L ξ (W.P.omegaSharp e) ∧
    W.Reads ((S.C i).E.levi (d.e i)).pair e ∧
    W.Reads ((S.C i).E.levi (r.e i)).pair e' ∧
    W.P.omegaSharp e' ≠ W.P.omegaSharp e ∧ (f i).val = U.project s ξ g

/-- The finite sum of transferred evaluations after restriction of support.
`a` weights finite distinguished places and `b` the remaining summands. -/
structure Expansion (S : Family R V) where
  J : Type
  terms : Finset J
  row : J → S.Point
  a : J → ℂ
  b : J → ℂ

namespace Expansion
variable (T : Expansion S)

def term (f : S.Test) (x : T.J) : ℂ :=
  T.a x * transfer (T.row x) (S.total (PiTensorProduct.tprod ℂ f)) +
    T.b x * transfer (T.row x) (S.constants (PiTensorProduct.tprod ℂ f))

def sum (f : S.Test) : ℂ := ∑ x ∈ T.terms, T.term f x

/-- Two zero constant terms from the support conditions, or two different
characters on projected tests. No constraint on the competing epsilon values. -/
def Separates (f : S.Test) (x : T.J) : Prop :=
  x ∈ T.terms ∧ ∀ y ∈ T.terms, y ≠ x →
    (∃ i j, i ≠ j ∧ c (T.row y) i (f i) = 0 ∧ c (T.row y) j (f j) = 0) ∨
    ∃ i j, i ≠ j ∧ Mismatch (T.row x) (T.row y) f i ∧ Mismatch (T.row x) (T.row y) f j

end Expansion

/-- Local rows reached by the isolated finite sums for every allowed local
test. A different global test can be chosen for each local input. -/
def reached (S : Family R V) (i : ↥V) (e : (S.C i).E.Idx) :
    Set (((S.C i).E.levi e).pair.N.rows ((S.C i).E.levi e).Y.E) :=
  {p | ∀ g : S.allowed i, ∃ (f : S.Test) (T : Expansion S) (x : T.J),
    f i = g ∧ Applicable S f ∧ T.Separates f x ∧ T.a x ≠ 0 ∧
    (∀ j, j ≠ i → c (T.row x) j (f j) ≠ 0) ∧ T.sum f = 0 ∧
    ∃ h : (T.row x).e i = e, h ▸ (T.row x).p i = p}

/-- The finite-place isolation step. The vanishing expansion and the
existence of sufficiently many test families enter through `reached`. -/
def IsolationStatement : Prop :=
  SharpConstant.Statement → SharpProjectionStatement.{0,0} → FiniteEpsilon.Statement →
  AlmostAuxiliaryRestriction.{0} → DenseCriterion.{0} →
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M}
    {R : ProperLeviMap D E} {V : Finset (FinitePlace F)} (S : Family R V),
    (∀ (f : S.Test) (T : Expansion S) (x : T.J), T.Separates f x →
      T.sum f = T.term f x ∧ ∀ i, c (T.row x) i (f i) = 0 →
        T.sum f = T.a x * (defect (T.row x) i (f i) *
          ∏ j ∈ Finset.univ.erase i, c (T.row x) j (f j))) ∧
    ∀ i : ↥V, let Q := (S.B i).index
      let X := Twisted.exceptional (S.A i).t (S.B i).P.value
      (∀ e, reached S i e ⊆ kernelLocus (S.C i) Q X S.laws ((S.C i).E.levi e).pair) ∧
      (LocalCondition (S.C i) Q X S.laws → (∀ e, Dense (reached S i e)) →
        ∃! s : Factors (S.C i), Multiplies (S.C i) Q X S.laws s ∧ Normalized (S.C i) Q X S.laws s)

end Langlands.Stabilization.Local.FiniteEpsilon
