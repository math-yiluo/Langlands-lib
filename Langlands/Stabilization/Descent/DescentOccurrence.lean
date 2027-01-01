import Langlands.Stabilization.Descent.DescentMaximal
import Langlands.Stabilization.Descent.DescentSubsystem

/-! # The exceptional calculation with coverage at a single occurrence -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open Langlands.Global DescentSimultaneous DescentCoverage DescentMaximal DescentSubsystem
open Endoscopy.Nonstandard Nonstandard Nonstandard.Local

universe v w v' w' u r
universe i j k l m o x y b e h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7

namespace DescentOccurrence

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {T : Triple A B} {U : Ordinary.{r} A V} {W : Ordinary.{r} B V}
  {M : Presentations.{r}} {R : Presentation.{r} T V}

/-- Only the underlying system and its index change. -/
def focus (L : Auxiliary U W) : Auxiliary U W where
  system := keep L.system L.index
  parameters := restrict L.system L.index L.parameters
  index := root L.system L.index
  z := L.z
  exceptional := L.exceptional
  first := L.first
  second := L.second
  constant := L.constant

/-- Use precisely the same two test maps, remainder, germs and product tests. -/
def restricted (X : Calculation R M) (small : X.rest.Strict) : R.Exceptional M where
  L := focus X.L
  chambers := X.chambers
  smaller := ⟨X.rest.J, X.rest.row, X.rest.weight, small⟩
  germs := X.germs
  branches := X.branches
  factors := X.factors
  test := X.test

end DescentOccurrence

open DescentOccurrence

/-- A realized auxiliary occurrence supplies a leaf of the factorization
at any presentation within the cost budget, directly or via enlargement. -/
def DescentOccurrenceStatement : Prop :=
  DescentRankStatement → NonstandardBoundStatement → DescentStrictStatement →
  DescentSubsystemStatement.{r} → DescentCoverageStatement.{v,w,v',w',u,r} →
  ∀ (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{r}) (n : ℕ), H.Ready n →
  ∀ {F : Type} [Field F] [NumberField F] {A B : Pinned F} {T : Triple A B}
    {S : Finset (Place F)} (R : Presentation.{r} T S) (X : Calculation R M),
    inductionBound T ≤ n → X.Inputs → Realized H ⟨S, X.L.system, X.L.index⟩ →
    (∃ small : X.rest.Strict, (restricted X small).Conditions) ∧
    Presentation.Decomposition.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r}
      M n R ∧
    ∀ {V : Finset (Place F)} (R₀ : Presentation.{r} T V),
      Presentation.ExpansionTo.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r}
        R R₀ M →
      Presentation.Decomposition.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,r}
        M n R₀

end Langlands.Stabilization.Descent
