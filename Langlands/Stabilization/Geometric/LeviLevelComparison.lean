import Langlands.Stabilization.Geometric.LeviLevelTransfer
import Langlands.Stabilization.Geometric.EndoscopicLevelForms

/-! # The two geometric level differences of Proposition 10.3 -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)}

namespace CoefficientCase.Enlargement

/-- Matched auxiliary tests, their enlargement, and the unit transfer and
support conditions for the auxiliary pairing in (10.12). -/
structure LevelTransfers (Y : A.Enlargement S) (u : Y.P.tests) (f : A.T.space) where
  original : A.C.FormSupport .orbital
  enlarged : Y.C.FormSupport .elliptic
  matchesV : A.C.proper.Matches
  matchesS : Y.C.proper.Matches
  g : ∀ e, (A.C.proper.aux e).tests.space
  gS : ∀ e, (Y.C.proper.aux e).tests.space
  matchV : ∀ e, (A.C.proper.aux e).Match f (g e)
  matchS : ∀ e, (Y.C.proper.aux e).Match (Y.P.tensor f u) (gS e)
  σ : A.C.proper.reps.Index ↪ Y.C.proper.reps.Index
  Q : ∀ e, Y.AuxiliaryEnlargement e (σ e)
  weight : ∀ e, (Y.C.proper.aux (σ e)).weight = (A.C.proper.aux e).weight
  unit : ∀ e (x : ↥(Q e).D.Δ), (Q e).D.endoscopic x.val ((Q e).P.tensor (g e) (Q e).unit) =
    ((Y.C.proper.aux (σ e)).image ((Q e).transport x)).elim 0
      fun d => Y.D.endoscopic d (Y.P.tensor f u)
  products : ∀ e, ∀ x ∈ (Q e).D.Δ,
    (∃ d ∈ (A.C.proper.aux e).basis.Δ, ∃ l ∈ (Q e).I.stableClasses,
        (Q e).I.productE d l = x) ∨
      (Q e).D.endoscopic x ((Q e).P.tensor (g e) (Q e).unit) = 0
  outside : ∀ e', e' ∉ Set.range σ → ∀ x : ↥(Y.C.proper.aux e').basis.Δ,
    ((Y.C.proper.aux e').image x).elim 0 (fun d => Y.D.endoscopic d (Y.P.tensor f u)) = 0

/-- The smaller stable difference, evaluated entirely at the original places. -/
def LevelTransfers.gap {Y : A.Enlargement S} {u : Y.P.tests} {f : A.T.space}
    (H : Y.LevelTransfers u f) (e : A.C.proper.reps.Index) : ℂ :=
  A.C.lowerForm .orbital e (H.g e) -
    A.C.auxiliaryForm (fun x => (H.Q x.1).coefficient x.2) e (H.g e)

end CoefficientCase.Enlargement

namespace OrbitalLevis.Level

variable {L : OrbitalLevis A} (X : L.Level S) (W : L.WeylOrders)
    (t : ∀ j, (L.levi j).M.T.space)

/-- The proper terms in the invariant expansion on constant terms `t`. -/
def invariantProper : ℂ :=
  ∑ᶠ j, W.ratio j * ∑ᶠ e, (X.sub j).row (X.r j) e * (L.levi j).M.D.invariant e (t j)

/-- The form denoted by `I^{E,0}_orb(f,S)` on p. 138. -/
def endoscopicProper : ℂ :=
  ∑ᶠ j, W.ratio j * ∑ᶠ e, (X.sub j).I.leviEndoscopicCoefficient (X.sub j).C (X.r j) e *
    (L.levi j).M.D.invariant e (t j)

/-- The form denoted by `S^{G,0}_orb(f,S)` on p. 138. -/
def stableProper (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ) : ℂ :=
  ∑ᶠ j, W.ratio j * ∑ᶠ d, (X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j) d *
    (L.levi j).M.D.endoscopic d (t j)

variable (f : A.T.space) (sM : ∀ j, (X.sub j).I.Stable → ℂ)

/-- One instance of the geometric input to Proposition 10.3. `expansion`
is the inductive stable formula for the proper auxiliary groups. `invariant`
is the ordinary proper Levi expansion when the ambient group is quasi-split. -/
structure GapData where
  constant : ∀ j, (L.levi j).constantTerm f (t j)
  invariant : A.G.toMultipleGroup.IsQuasiSplit → X.full.invariantGap X.unit f = X.invariantProper W t
  transfers : X.full.LevelTransfers X.unit f
  system : UnramifiedLeviSystem.{r,u,r}
  unram : ∀ j, (X.sub j).C.proper.reps.Index → Prop
  localData : ∀ j, (X.sub j).LeviLevelData system (unram j) (X.r j) (t j)
  large : A.G.toMultipleGroup.IsQuasiSplit → ∀ j, (X.sub j).StableLarge (t j) (sM j)
  D : LeviExtensionSum.{r,u,r,u} A.C.proper.reps.Index
  C : LeviCorrespondence A.G D
  smaller : ∀ e, D.Prime e → ℂ
  expansion : ∀ e, transfers.gap e = ∑ᶠ i, D.primeRatio e i * smaller e i
  support : D.Supported
  pairs : D.PairClasses.{r,u,r,u,s} (fun e => (A.C.proper.aux e).weight) smaller
  products : ∀ R d, Nonempty (C.LevelProducts system R d)
  classes : C.Classes.{u,r,u,r,u,u,s} W.ratio
    (fun j => (X.sub j).levelRows (unram j) (X.r j) (t j))
  labels : A.G.toMultipleGroup.IsQuasiSplit → L.Index ≃ D.Star
  ratio : ∀ h j, D.ratio (labels h j) = W.ratio j
  rows : ∀ h j, C.Transport (labels h j) ((X.sub j).levelRows (unram j) (X.r j) (t j))
  stable : ∀ h j d i, C.S (labels h j) d i =
    (X.sub j).levelStable (unram j) (X.r j) (t j) (sM j) ((rows h j).datum d) ((rows h j).index d i)

end OrbitalLevis.Level

/-- The two identities of forms on pp. 138–141, including support of the
summands at each proper Levi on this test. -/
def LeviLevelComparisonStatement : Prop :=
  EndoscopicLevelFormsStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {L : OrbitalLevis A}
    (X : L.Level S) (W : L.WeylOrders) (t : ∀ j, (L.levi j).M.T.space)
    (f : A.T.space) (sM : ∀ j, (X.sub j).I.Stable → ℂ)
    (hM : A.G.toMultipleGroup.IsQuasiSplit → ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit),
    Nonempty (X.GapData.{u,v,w,r,s} W t f sM) →
    (∀ j, (Function.support fun e => (X.sub j).I.leviEndoscopicCoefficient (X.sub j).C (X.r j) e *
      (L.levi j).M.D.invariant e (t j)).Finite) ∧
    X.full.endoscopicGap X.unit f = X.endoscopicProper W t ∧
    ∀ h : A.G.toMultipleGroup.IsQuasiSplit,
      (∀ j, (Function.support fun d => (X.sub j).I.leviStableCoefficient (X.sub j).C
        (hM h j) (sM j) d * (L.levi j).M.D.endoscopic d (t j)).Finite) ∧
      X.full.stableGap X.unit h f = X.stableProper W t (hM h) sM

end Langlands.Stabilization.Geometric
