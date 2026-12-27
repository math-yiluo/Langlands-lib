import Langlands.Stabilization.Geometric.OrdinaryLeviExpansion

/-! # Simultaneous construction of the geometric traces of §10 -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange Vanishing

namespace OrdinaryFamily.Solution.Levels

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F} {U : A.Solution} (D : U.Levels)

/-- Invariant traces and the weighted local distributions on a family closed
under the proper auxiliary groups occurring in (10.1). -/
structure TraceData (P : Set ↥A.settings) where
  closed : ∀ i : ↥P, ∀ e, (A.system U.a).next i.val e ∈ P
  I : ∀ i : ↥P, i.val.val.T.space →ₗ[ℂ] ℂ
  X : ∀ i : ↥P, GeometricLeviExpansion.{0,0,0,0,0} (D.L i.val)

namespace TraceData

variable {D} {P : Set ↥A.settings} (R : D.TraceData P)

abbrev next (i : ↥P) (e : (A.transfers i.val).reps.Index) : ↥P :=
  ⟨(A.system U.a).next i.val e, R.closed i e⟩

/-- The local and orbit identifications on a test in (10.8) and (10.9).
The auxiliary summands use the prescribed weighted rows at the next setting. -/
structure Rows (i : ↥P) (f : i.val.val.T.space) where
  g : ∀ e, ((A.transfers i.val).aux e).tests.space
  matched : ∀ e, ((A.transfers i.val).aux e).Match f (g e)
  E : LeviExtensionSum.{0,0,0,0} (A.transfers i.val).reps.Index
  prime : ∀ e, E.Prime e ≃ (D.L (R.next i e).val).Index
  primeRatio : ∀ e j, E.primeRatio e j = (R.X (R.next i e)).ratio (prime e j)
  support : E.Supported
  pairs : E.PairClasses.{0,0,0,0,0} (fun e => ((A.transfers i.val).aux e).weight)
    (fun e j => ((R.X (R.next i e)).rows (g e) (prime e j)).evaluate
      ((R.X (R.next i e)).stableValue (g e) (prime e j)))
  C : LeviCorrespondence i.val.val.G E
  formula : C.LocalFormula
  split : i.val.val.G.toMultipleGroup.IsQuasiSplit → ∀ r, ComesFrom C.twist (C.map r)
  missing : ∀ r, ¬ ComesFrom C.twist (C.map r) → ∀ d k,
    GlobalLeviValue C.twist (C.map r) i.val.val.T f (C.I r d k)
  classes : C.Classes.{0,0,0,0,0,0,0} (R.X i).ratio ((R.X i).rows f)
  labels : i.val.val.G.toMultipleGroup.IsQuasiSplit → (D.L i.val).Index ≃ E.Star
  ratio : ∀ h j, E.ratio (labels h j) = (R.X i).ratio j
  rows : ∀ h j, C.Transport (labels h j) ((R.X i).rows f j)
  stable : ∀ h j d k, C.S (labels h j) d k =
    (R.X i).stableValue f j ((rows h j).datum d) ((rows h j).index d k)

/-- The stability and local vanishing needed to continue the recursion are
required on the proper auxiliary groups only. `InnerLevis` also imposes the
orbital stability hypothesis for proper Levis. -/
structure Inputs : Prop where
  inner : ∀ i, D.InnerLevis i.val (R.X i)
  orbital : ∀ i : ↥P, U.StableBelow i.val .orbital
  localBelow : ∀ i e, (R.X (R.next i e)).StableLocal
  invariant : ∀ i f, D.InvariantTrace i.val (R.X i) (R.I i) f
  support : ∀ i f j, ((R.X i).inner j).WeightedSupport (fun x => (R.X i).I j x f)
  rows : ∀ i f, Nonempty (R.Rows i f)

abbrev Traces (U : A.Solution) (P : Set ↥A.settings) :=
  ∀ i : ↥P, GeometricTrace (U.problem i.val)

variable (T : Traces U P)

/-- Restriction to the immediate auxiliary settings of a single trace family. -/
abbrev below (i : ↥P) : U.AuxiliaryTraces i.val := fun e => T (R.next i e)

/-- The recursions specify the invariant part and all lower values. -/
def Solves : Prop := ∀ i, (R.below T i).Step (R.I i) (T i)

/-- The expansions on each setting, with stability of the full trace on the
auxiliary groups and the stability criterion on the current group. -/
def Expansions : Prop :=
  ∀ i, (R.below T i).Stable ∧ D.TraceInputs i.val (R.X i) (R.below T i) (R.I i) ∧
    D.TraceExpansions i.val (R.X i) (R.below T i) (R.I i) (T i) ∧
    ∀ h, (R.X i).StableLocal →
      (i.val.val.D.stablyNull ≤ LinearMap.ker ((T i).residual h) ↔
        (U.problem i.val).C.ResidualStable .orbital h)

end TraceData
end OrdinaryFamily.Solution.Levels

/-- Equations (10.1)–(10.5) throughout a family of proper auxiliary groups,
with the smaller expansions and full trace stability obtained by induction. -/
def OrdinaryTraceInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {A : OrdinaryFamily F},
    A.Inputs → ∀ {U : A.Solution} {D : U.Levels} {P : Set ↥A.settings} (R : D.TraceData P),
      R.Inputs → (∃! T, R.Solves T) ∧ ∀ T, R.Solves T → R.Expansions T

end Langlands.Stabilization.Geometric
