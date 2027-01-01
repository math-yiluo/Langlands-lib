import Langlands.Stabilization.Descent.DescentCoverage

/-! # The distinguished maximal term in the global cost step -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open Langlands.Global StableParameters DescentSimultaneous DescentCoverage DescentRank DescentStrict
open Endoscopy.Nonstandard Nonstandard Nonstandard.Bound Nonstandard.Local
open scoped Classical

universe v w v' w' u r

namespace DescentMaximal

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {T : Triple A B} {U : Ordinary.{r} A V} {W : Ordinary.{r} B V}

/-- A nonconstant component has a reduction in the dimension budget
missing at least one of the equality conditions of III.6. -/
def Nonsaturated (n : ℕ) (T : Triple A B) : Prop :=
  ∀ i : Vertex B, ∃ k : Kind, Profile (scales T i) k ∧
    (k.cost = 0 ∨ ∃ R : Reduction i, Fits k R.host R.copies ∧ R.total ≤ n ∧ ¬ R.Saturated k n)

/-- The other terms of the two descent expansions, before bounding their costs. -/
structure Remainder (L : Auxiliary U W) (M : Presentations.{r}) where
  J : Type
  [finite : Fintype J]
  row : L.Test → J → M.Row V
  weight : J → ℕ
  proper : ∀ t j, Nonsaturated L.rank (row t j).T

attribute [instance] Remainder.finite

variable {M : Presentations.{r}} {L : Auxiliary U W} {R : Presentation.{r} T V}

def Remainder.Strict (Y : Remainder L M) : Prop :=
  ∀ t j, inductionBound (Y.row t j).T < L.rank

def Remainder.smaller (Y : Remainder L M) (h : Y.Strict) : L.Smaller M :=
  ⟨Y.J, Y.row, Y.weight, h⟩

/-- The chamber expansions and product tests at the auxiliary occurrence.
The exceptional geometric comparison is obtained from the earlier hosts. -/
structure Calculation (R : Presentation.{r} T V) (M : Presentations.{r}) where
  L : Auxiliary R.U R.W
  chambers : Chambers L.coords
  rest : Remainder L M
  germs : Germs R.D
  branches : germs.BranchSum
  factors : branches.Factors
  test : (∀ v, (branches.R v).aux.Q) → L.Test

namespace Calculation

variable (X : Calculation R M)

def exceptional (h : X.rest.Strict) : R.Exceptional M :=
  ⟨X.L, X.chambers, X.rest.smaller h, X.germs, X.branches, X.factors, X.test⟩

structure Inputs : Prop where
  dimension : inductionBound T = X.L.rank
  positive : 0 < X.L.rank
  centre : (X.L.parameters.data X.L.index).CentreCompatibility
  endoscopic : ∀ h, (X.rest.smaller h).endoscopic X.chambers R.D R.E
  invariant : ∀ h, (X.rest.smaller h).invariant X.chambers R.D R.C
  rational : ∀ i, (X.L.parameters.data i).RationalLocalization
  localization : X.L.parameters.EndoscopicLocalization
  stableFirst : R.U.input.IsStable R.U.unipotent
  stableSecond : R.W.input.IsStable R.W.unipotent
  slicesFirst : ∀ J, R.C.Represents R.D.dg J → FiniteSlices R.D.first J
  slicesSecond : ∀ J, R.E.Represents R.D.dh J → FiniteSlices R.D.second J
  connected : ∀ v, Subsingleton (X.branches.R v).Γ
  separates : ∀ v, (X.branches.R v).Separates
  orbital : X.factors.Orbital
  products : X.factors.Products R.C R.E X.L X.test

end Calculation
end DescentMaximal

open DescentMaximal

/-- Comparison at the new cost using the particular auxiliary host. The
last clause also constructs the auxiliary input for factorization. -/
def DescentMaximalStatement : Prop :=
  DescentRankStatement → NonstandardBoundStatement → DescentStrictStatement →
  DescentCoverageStatement.{v,w,v',w',u,r} → NonstandardCorrectionStatement.{r} →
  NonstandardTransferFormulaStatement.{r} →
  (∀ {F : Type} [Field F] [NumberField F] {A B : Pinned F} (T : Triple A B) (n : ℕ),
    0 < n → Nonsaturated n T → inductionBound T < n) ∧
  ∀ (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{r}) (n : ℕ), M.Below n → H.Ready n →
    ∀ (F : Type) [Field F] [NumberField F] (A B : Pinned F) (T : Triple A B)
      (V : Finset (Place F)) (g : GoodPlaces T V), inductionBound T = n →
      let R := M.atTriple F A B T V g
      ∀ (X : Calculation R M), X.Inputs →
        X.rest.Strict ∧
        (Realized H ⟨V, X.L.system, X.L.index⟩ →
          R.D.Corrected R.C R.E X.L ∧ (∀ t, R.D.difference R.C R.E X.L t = 0) ∧
          R.D.Correspond R.C R.E) ∧
        (CoversParticular H n X.L.system → ∃ h, (X.exceptional h).Conditions)

end Langlands.Stabilization.Descent
