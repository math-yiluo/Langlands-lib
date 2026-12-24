import Langlands.Stabilization.Geometric.OrdinaryLevels

/-! # Identification of the smaller stable distributions in §7 -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrdinaryFamily.Solution

variable {F : Type} [Field F] [NumberField F] {A : OrdinaryFamily F}
    (U : A.Solution) (i : ↥A.settings) (k : GeometricRange)

/-- The full residual on the quasi-split auxiliary setting. -/
def auxiliaryResidual (e : (A.transfers i).reps.Index)
    (g : ((A.transfers i).aux e).tests.space) : ℂ :=
  (U.problem ((A.system U.a).next i e)).C.residualForm k ((A.transfers i).aux e).quasiSplit g

/-- Stability on the immediate auxiliary settings alone. -/
def StableBelow : Prop :=
  ∀ e, (U.problem ((A.system U.a).next i e)).C.ResidualStable k ((A.transfers i).aux e).quasiSplit

/-- Evaluation after restricting the auxiliary coefficients to the stable
basis agrees with evaluation of the entire smaller residual. -/
def IdentifiesBelow : Prop :=
  ∀ e, ∀ g ∈ k.tests ((A.transfers i).aux e).tests,
    (U.problem i).C.lowerForm k e g = U.auxiliaryResidual i k e g

/-- The matching tests stay in the indicated range and every such choice
computes the same geometric distribution using full smaller residuals. -/
def MatchedExpansion : Prop :=
  ∀ f ∈ k.tests i.val.T,
    let Matches := fun g : ∀ e, ((A.transfers i).aux e).tests.space =>
      ∀ e, g e ∈ k.tests ((A.transfers i).aux e).tests ∧ ((A.transfers i).aux e).Match f (g e)
    (∃ g, Matches g) ∧ ∀ g, Matches g →
      (U.problem i).C.endoscopicForm k f =
        (∑ᶠ e, (((A.transfers i).aux e).weight : ℂ) * U.auxiliaryResidual i k e (g e)) +
          if h : i.val.G.toMultipleGroup.IsQuasiSplit then (U.problem i).C.residualForm k h f else 0

end OrdinaryFamily.Solution

/-- For (7.5) and (7.6), precisely smaller stability allows replacing the
stable restrictions by the full smaller distributions on their test ranges. -/
def AuxiliaryResidualsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {A : OrdinaryFamily F},
    A.Inputs → ∀ (U : A.Solution) (i : ↥A.settings) (k : GeometricRange),
      i.val.UsesRange (A.large i.val.V) k → (k = orbital → Nonempty U.Levels) →
      (U.StableBelow i k ↔ U.IdentifiesBelow i k) ∧
      (U.StableBelow i k → U.MatchedExpansion i k)

end Langlands.Stabilization.Geometric
