import Langlands.Stabilization.Geometric.AuxiliaryResiduals
import Langlands.Stabilization.Geometric.GeometricTrace

/-! # The full trace on a solution of the ordinary recursion -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrdinaryFamily.Solution

variable {F : Type} [Field F] [NumberField F] {A : OrdinaryFamily F}
    (U : A.Solution) (i : ↥A.settings)

/-- The traces already constructed at the immediate auxiliary settings. -/
abbrev AuxiliaryTraces :=
  ∀ e : (A.transfers i).reps.Index, GeometricTrace (U.problem ((A.system U.a).next i e))

variable {U i} (B : U.AuxiliaryTraces i)

/-- Stability of the smaller full residuals, as required before (10.1). -/
def AuxiliaryTraces.Stable : Prop :=
  ∀ e, ((A.transfers i).aux e).basis.stablyNull ≤
    LinearMap.ker ((B e).residual ((A.transfers i).aux e).quasiSplit)

/-- A full trace at this step uses the specified invariant trace and the
actual residuals of the smaller traces on the stable quotients. -/
def AuxiliaryTraces.Step (I : i.val.T.space →ₗ[ℂ] ℂ) (T : GeometricTrace (U.problem i)) : Prop :=
  T.invariant = I ∧ ∀ e g, T.lowerValue e g = (B e).residual ((A.transfers i).aux e).quasiSplit g

/-- Equations (10.1) and (10.2), and the expansion of (10.6) on the
immediate auxiliary groups when their orbital residuals are stable. -/
def AuxiliaryTraces.Equations [DecidableEq (Place F)] (I : i.val.T.space →ₗ[ℂ] ℂ)
    (T : GeometricTrace (U.problem i)) : Prop :=
  (i.val.G.toMultipleGroup.IsQuasiSplit → T.endoscopic = I) ∧
  ∀ f : i.val.T.space, ∀ g : ∀ e, ((A.transfers i).aux e).tests.space,
    (∀ e, ((A.transfers i).aux e).Match f (g e)) →
    T.endoscopic f =
      (∑ᶠ e, (((A.transfers i).aux e).weight : ℂ) *
        (B e).residual ((A.transfers i).aux e).quasiSplit (g e)) +
        (if h : i.val.G.toMultipleGroup.IsQuasiSplit then T.residual h f else 0) ∧
    (Nonempty U.Levels → U.StableBelow i orbital →
      T.difference f = ∑ᶠ e, (((A.transfers i).aux e).weight : ℂ) *
        (B e).residualDifference ((A.transfers i).aux e).quasiSplit (g e))

end OrdinaryFamily.Solution

/-- A single induction step of the full geometric recursion, including
existence and uniqueness of the maps to the auxiliary stable quotients. -/
def OrdinaryTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {A : OrdinaryFamily F},
    A.Inputs → ∀ (U : A.Solution) (i : ↥A.settings) (I : i.val.T.space →ₗ[ℂ] ℂ)
      (B : U.AuxiliaryTraces i),
      (B.Stable ↔ ∃! T, B.Step I T) ∧
      ∀ T, B.Step I T → B.Equations I T

end Langlands.Stabilization.Geometric
