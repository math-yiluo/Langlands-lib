import Langlands.Stabilization.Geometric.OrdinaryTrace
import Langlands.Stabilization.Geometric.GeometricLeviExpansion
import Langlands.Stabilization.Vanishing.GlobalVanishing

/-! # Proper Levi expansions in the ordinary recursion -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Global
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange Vanishing

variable {F : Type} [Field F] [NumberField F]

/-- Identification with the geometric form of §9 at exactly the specified
twist, rational Levi map, central data, set of places and test. -/
inductive GlobalLeviValue :
    {G : GlobalKGroup F} → (t : GlobalQuasiSplitTwist G) →
    {R : GroupScheme (Spec (CommRingCat.of F))} → (R ⟶ t.star.G) →
    {Z : GlobalCentralTorus G} → {ζ : Z.Character} → {V : Finset (Place F)} →
    (T : GeometricTests ζ V) → T.space → ℂ → Prop where
  | geometric {S : Setting F} {Z : GlobalCentralTorus S.G} {ζ : Z.Character}
      {V : Finset (Place F)} [Nonempty ↥V] {R : GroupScheme (Spec (CommRingCat.of F))}
      {r : R ⟶ S.twist.star.G} {D : LeviDatum ζ V r} {J : SourceTests S ζ V}
      {T : GeometricTests ζ V} {C : ZCover S} {P : Marking D J C} (H : GlobalTests J T)
      (B : GeometricInduction P) (L : StableSplitting B) (σ : ↥D.indices.geometric.Δ)
      (f : T.space) : GlobalLeviValue S.twist r T f (geometricForm H B σ f)

namespace OrdinaryFamily.Solution.Levels

variable [DecidableEq (Place F)] {A : OrdinaryFamily F} {U : A.Solution}
    (D : U.Levels) (i : ↥A.settings) (X : GeometricLeviExpansion.{0,0,0,0,0} (D.L i))

/-- The inner Levi systems used in the weighted sums are those of the
same solution, with stability of their orbital residuals when defined. -/
def InnerLevis : Prop :=
  ∀ j, (∃ m, (⟨U.problem m, D.L m⟩ : Σ B : CoefficientCase.{0,0,0,0} F, OrbitalLevis B) =
      ⟨((D.L i).levi j).M, X.inner j⟩) ∧
    (∀ h, ((D.L i).levi j).M.C.ResidualStable orbital h) ∧
    ∀ e, (((D.L i).levi j).M.C.proper.aux e).weight ≠ 0

variable (B : U.AuxiliaryTraces i) (I : i.val.T.space →ₗ[ℂ] ℂ) (f : i.val.T.space)

/-- Smaller stable expansions, descent of the weights and identification
of the local rows in (10.8) on a fixed test. -/
structure AuxiliaryRows where
  g : ∀ e, ((A.transfers i).aux e).tests.space
  matched : ∀ e, ((A.transfers i).aux e).Match f (g e)
  Y : ∀ e, GeometricLeviExpansion.{0,0,0,0,0} (D.L ((A.system U.a).next i e))
  expansion : ∀ e, (B e).residualDifference ((A.transfers i).aux e).quasiSplit (g e) =
    (Y e).stableSum (g e)
  P : LeviExtensionSum.{0,0,0,0} (A.transfers i).reps.Index
  prime : ∀ e, P.Prime e ≃ (D.L ((A.system U.a).next i e)).Index
  primeRatio : ∀ e j, P.primeRatio e j = (Y e).ratio (prime e j)
  support : P.Supported
  pairs : P.PairClasses.{0,0,0,0,0} (fun e => ((A.transfers i).aux e).weight)
    (fun e j => ((Y e).rows (g e) (prime e j)).evaluate ((Y e).stableValue (g e) (prime e j)))
  C : LeviCorrespondence i.val.G P
  formula : C.LocalFormula
  split : i.val.G.toMultipleGroup.IsQuasiSplit → ∀ R, ComesFrom C.twist (C.map R)
  missing : ∀ R, ¬ ComesFrom C.twist (C.map R) → ∀ d k,
    GlobalLeviValue C.twist (C.map R) i.val.T f (C.I R d k)
  classes : C.Classes.{0,0,0,0,0,0,0} X.ratio (X.rows f)
  labels : i.val.G.toMultipleGroup.IsQuasiSplit → (D.L i).Index ≃ P.Star
  ratio : ∀ h j, P.ratio (labels h j) = X.ratio j
  rows : ∀ h j, C.Transport (labels h j) (X.rows f j)
  stable : ∀ h j d k, C.S (labels h j) d k =
    X.stableValue f j ((rows h j).datum d) ((rows h j).index d k)

/-- Invariant geometric expansion on the quasi-split group with the
ordinary orbital form and the local identifications on ordinary indices. -/
def InvariantTrace : Prop :=
  i.val.G.toMultipleGroup.IsQuasiSplit →
    ∃ W : ∀ j, ((D.L i).levi j).M.D.Γ → ℂ,
      (∀ j, ∀ x ∈ (X.inner j).Γ, X.I j x f = W j x) ∧
      I f - A.form i orbital (Or.inl rfl) ⟨f, Submodule.mem_top⟩ =
        ∑ᶠ j, X.ratio j * ∑ᶠ x ∈ (X.inner j).Γ, ((D.L i).levi j).M.C.a x * W j x

def TraceInputs : Prop :=
  D.InnerLevis i X ∧ U.StableBelow i orbital ∧
  ∀ f : i.val.T.space, D.InvariantTrace i X I f ∧
    (∀ j, (X.inner j).WeightedSupport (fun x => X.I j x f)) ∧
    Nonempty (D.AuxiliaryRows i X B f)

/-- Both geometric expansions. Stability of the local terms and their
vanishing for proper data are needed for the identity-datum formula. -/
def TraceExpansions (T : GeometricTrace (U.problem i)) : Prop :=
  B.Equations I T ∧
  (∀ f, X.Inputs T f ∧ T.endoscopicDifference f = X.endoscopicSum f ∧
    ∀ h, T.residualDifference h f = X.stableSum f) ∧
  ∀ h, X.StableLocal →
    (∀ f, T.residualDifference h f = X.identitySum h f) ∧
    ∀ f ∈ i.val.D.stablyNull, T.residualDifference h f = 0

end OrdinaryFamily.Solution.Levels

/-- Theorem 10.1 in an ordinary family with the trace construction and
the use of the global vanishing theorem at noncorresponding Levis. -/
def OrdinaryLeviExpansionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {A : OrdinaryFamily F},
    A.Inputs → ∀ {U : A.Solution} (D : U.Levels) (i : ↥A.settings)
      (X : GeometricLeviExpansion.{0,0,0,0,0} (D.L i)) (B : U.AuxiliaryTraces i)
      (I : i.val.T.space →ₗ[ℂ] ℂ), B.Stable → D.TraceInputs i X B I →
      ∃! T, B.Step I T ∧ D.TraceExpansions i X B I T

end Langlands.Stabilization.Geometric
