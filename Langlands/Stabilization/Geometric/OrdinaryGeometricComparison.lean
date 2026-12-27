import Langlands.Stabilization.Geometric.OrdinaryLevelInduction
import Langlands.Stabilization.Geometric.OrdinaryTraceInduction
import Langlands.Stabilization.Geometric.OrdinarySL2

/-! # From the elliptic comparisons to the full geometric expansions -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrdinaryFamily.Solution.Levels.TraceData

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F} {U : A.Solution} {D : U.Levels} {P : Set ↥A.settings}
    (R : D.TraceData P)

/-- Level data on `Q` and weighted geometric data on `P ⊆ Q`. The smaller
elliptic comparisons concern the proper auxiliary groups and the proper
Levis. The member `m` identifies the entire inner Levi system. -/
structure ComparisonInputs (Y : D.StableLevels) (Q : Set ↥A.settings) : Prop where
  included : P ⊆ Q
  levels : ∀ i ∈ Q, Y.LocalInputs i
  products : ∀ i ∈ Q, D.Products i
  auxiliary : ∀ i ∈ Q, ∀ e, let n := (A.system U.a).next i e
    n ∈ Q ∧ D.GlobalOne n
  levi : ∀ i : ↥P, ∀ j, ∃ m ∈ Q, D.GlobalOne m ∧
    (⟨U.problem m, D.L m⟩ : Σ B : CoefficientCase.{0,0,0,0} F, OrbitalLevis B) =
      ⟨((D.L i.val).levi j).M, (R.X i).inner j⟩
  weights : ∀ i : ↥P, ∀ j e, (((D.L i.val).levi j).M.C.proper.aux e).weight ≠ 0
  localBelow : ∀ i e, (R.X (R.next i e)).StableLocal
  invariant : ∀ i f, D.InvariantTrace i.val (R.X i) (R.I i) f
  support : ∀ i f j, ((R.X i).inner j).WeightedSupport (fun x => (R.X i).I j x f)
  rows : ∀ i f, Nonempty (R.Rows i f)

variable (T : Traces U P) (i : ↥P)

/-- The rank-one expansion after identifying the orbital contribution
with the supplied invariant orbital distribution. -/
def RankOne (M : SL2Diagonal (R.X i)) : Prop :=
  ∃ (q : i.val.val.G.toMultipleGroup.IsQuasiSplit)
    (h : IsEmpty ((D.L i.val).levi M.j).M.C.proper.reps.Index),
    let E := M.withFacts q h
    Nat.card (sl2DiagonalWeyl F) = 2 ∧ (R.X i).ratio M.j = 1 / 2 ∧
    ∀ f, E.orbital f = E.transferred f ∧ E.transferred f = E.stable f ∧
      R.I i f = A.form i.val orbital (Or.inl rfl) ⟨f, Submodule.mem_top⟩ + (1 / 2) * E.stable f ∧
      (T i).residual q f = (U.problem i.val).C.residualForm orbital q f + (1 / 2) * E.stable f

/-- Consequences at a setting where the elliptic comparison holds as well.
The stable expansion simplifies and the full residual is stable under the
additional local hypotheses at that setting. -/
def Comparison : Prop :=
  D.GlobalOnePrime i.val ∧
  (∀ f, (T i).endoscopic f = A.form i.val orbital (Or.inl rfl) ⟨f, Submodule.mem_top⟩ +
    (R.X i).endoscopicSum f) ∧
  (∀ q, (R.X i).StableLocal →
    i.val.val.D.stablyNull ≤ LinearMap.ker ((T i).residual q) ∧
    ∀ f, (T i).residual q f = (U.problem i.val).C.residualForm orbital q f +
      (R.X i).identitySum q f) ∧
  ∀ M, R.RankOne T i M

end OrdinaryFamily.Solution.Levels.TraceData

/-- The ordinary geometric reduction of §§7–10, with the full trace and
coefficient recursions on the same settings and the same solution. -/
def OrdinaryGeometricComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {A : OrdinaryFamily F},
    A.Inputs → ∀ {U : A.Solution} {D : U.Levels} {P : Set ↥A.settings} (R : D.TraceData P)
      (Y : D.StableLevels) (Q : Set ↥A.settings), R.ComparisonInputs Y Q →
    (∀ i ∈ Q, Y.Result i ∧ (D.GlobalOne i → D.GlobalOnePrime i)) ∧
    R.Inputs ∧ (∃! T, R.Solves T) ∧ ∀ T, R.Solves T →
      R.Expansions T ∧ ∀ i : ↥P, D.GlobalOne i.val → R.Comparison T i

end Langlands.Stabilization.Geometric
