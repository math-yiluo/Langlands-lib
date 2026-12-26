import Langlands.Stabilization.Geometric.OrdinaryPassage
import Langlands.Stabilization.Geometric.AuxiliaryLevel
import Langlands.Stabilization.Geometric.LevelUnitTransfer

/-! # Induction for the nonelliptic geometric coefficients -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]

namespace OrbitalLevis.Level

variable {B : CoefficientCase.{0,0,0,0} F} {L : OrbitalLevis B}
    {S : Finset (Place F)} (X : L.Level S)

/-- The support and first-component conditions on the enlarged test. -/
structure ProductDomains (f : B.T.space) : Prop where
  coverage : X.full.ProductCoverage X.unit f
  fullΓ : X.full.I.ellipticPreimage X.full.C ⊆ L.ΓE
  fullΔ : X.full.I.stablePreimage X.full.C ⊆ L.ΔE

/-- The inner sum for one proper Levi of an auxiliary group on p. 139. -/
def stableSummand (t : ∀ j, (L.levi j).M.T.space)
    (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ) (j : L.Index) : ℂ :=
  ∑ᶠ d, (X.sub j).I.leviStableCoefficient (X.sub j).C (hM j) (sM j) d *
    (L.levi j).M.D.endoscopic d (t j)

end OrbitalLevis.Level

namespace OrdinaryFamily.Solution.Levels

variable {A : OrdinaryFamily F} {U : A.Solution} (D : U.Levels)

/-- Unramified stable functions and the place ranges on the settings of
the ordinary solution. `extra` records separately justified exceptions. -/
structure StableLevels where
  sM : ∀ (i : ↥A.settings) S (h : i.val.V ⊆ S) j, ((D.X i S h).sub j).I.Stable → ℂ
  quasi : ∀ i : ↥A.settings, i.val.G.toMultipleGroup.IsQuasiSplit →
    ∀ j, ((D.L i).levi j).M.G.toMultipleGroup.IsQuasiSplit
  Vram : ↥A.settings → Finset (Place F)
  Vfund : ↥A.settings → Finset (Place F)
  extra : ↥A.settings → Finset (Place F)

namespace StableLevels

variable {D} (R : D.StableLevels) (i : ↥A.settings)

/-- Inputs to the rearrangement of the proper sums at a single test.
The pair classes relate individual proper Levi summands, with the
indicated prime Levi identification and Weyl ratio. -/
structure ComparisonRows (f : i.val.T.space)
    (g : ∀ e, ((A.transfers i).aux e).tests.space) (S : Finset (Place F)) (h : i.val.V ⊆ S) where
  system : UnramifiedLeviSystem.{0,0,0}
  T : (D.X i S h).full.TransferProducts (D.X i S h).unit f g system
  domains : (D.X i S h).ProductDomains f
  t : ∀ j, ((D.L i).levi j).M.T.space
  constant : ∀ j, ((D.L i).levi j).constantTerm f (t j)
  unram : ∀ j, ((D.X i S h).sub j).C.proper.reps.Index → Prop
  localData : ∀ j, ((D.X i S h).sub j).LeviLevelData system (unram j) ((D.X i S h).r j) (t j)
  large : i.val.G.toMultipleGroup.IsQuasiSplit →
    ∀ j, ((D.X i S h).sub j).StableLarge (t j) (R.sM i S h j)
  subΓ : ∀ j, ((D.X i S h).sub j).I.ellipticPreimage ((D.X i S h).sub j).C ⊆
    ((D.L i).levi j).M.C.ΓEell
  subΔ : ∀ j, ((D.X i S h).sub j).I.stablePreimage ((D.X i S h).sub j).C ⊆
    ((D.L i).levi j).M.C.ΔEell
  first : ∀ j d l, ((D.X i S h).sub j).I.productE d l ∈ ((D.X i S h).sub j).D.Δ →
    d ∈ ((D.L i).levi j).M.D.Δ
  fits : ∀ e, (T.Q e).Fits (B := (U.problem ((A.system U.a).next i e)).C)
    (D.X ((A.system U.a).next i e) S h).full (D.X ((A.system U.a).next i e) S h).unit
  auxDomains : ∀ e, (D.X ((A.system U.a).next i e) S h).ProductDomains (g e)
  elliptic : ∀ e, (D.X ((A.system U.a).next i e) S h).full.EllipticAt (D.X ((A.system U.a).next i e) S h).unit (g e)
  t' : ∀ e j, ((D.L ((A.system U.a).next i e)).levi j).M.T.space
  constant' : ∀ e j, ((D.L ((A.system U.a).next i e)).levi j).constantTerm (g e) (t' e j)
  stable' : ∀ e, (D.X ((A.system U.a).next i e) S h).StableInputs (t' e) (R.sM ((A.system U.a).next i e) S h)
  P : LeviExtensionSum.{0,0,0,0} (A.transfers i).reps.Index
  prime : ∀ e, P.Prime e ≃ (D.L ((A.system U.a).next i e)).Index
  primeRatio : ∀ e j, P.primeRatio e j = (D.W ((A.system U.a).next i e)).ratio (prime e j)
  support : P.Supported
  pairs : P.PairClasses.{0,0,0,0,0} (fun e => ((A.transfers i).aux e).weight)
    (fun e j => (D.X ((A.system U.a).next i e) S h).stableSummand (t' e)
      (R.quasi _ ((A.transfers i).aux e).quasiSplit) (R.sM ((A.system U.a).next i e) S h) (prime e j))
  C : LeviCorrespondence i.val.G P
  products : ∀ a d, Nonempty (C.LevelProducts system a d)
  classes : C.Classes.{0,0,0,0,0,0,0} (D.W i).ratio
    (fun j => ((D.X i S h).sub j).levelRows (unram j) ((D.X i S h).r j) (t j))
  labels : i.val.G.toMultipleGroup.IsQuasiSplit → (D.L i).Index ≃ P.Star
  ratio : ∀ q j, P.ratio (labels q j) = (D.W i).ratio j
  rows : ∀ q j, C.Transport (labels q j)
    (((D.X i S h).sub j).levelRows (unram j) ((D.X i S h).r j) (t j))
  stable : ∀ q j d k, C.S (labels q j) d k =
    ((D.X i S h).sub j).levelStable (unram j) ((D.X i S h).r j) (t j) (R.sM i S h j)
      ((rows q j).datum d) ((rows q j).index d k)

/-- Fix the transfers on `V` before passing to sufficiently large levels. -/
structure LocalInputs : Prop where
  good : R.Vram i ∪ R.Vfund i ⊆ i.val.V ∪ R.extra i
  discrete : i.val.T.DiscreteIndices (D.L i).ΔE
  data : ∀ f : i.val.T.space, ∃ g : ∀ e, ((A.transfers i).aux e).tests.space,
    (∀ e, ((A.transfers i).aux e).Match f (g e)) ∧
    ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
      (∀ v ∈ S \ i.val.V, (v ∉ R.Vram i ∧ v ∉ R.Vfund i) ∨ v ∈ R.extra i) →
      Nonempty (R.ComparisonRows i f g S h)

/-- The formulas use the prescribed stable functions. Global Theorem 1
on this setting enters only in the implication to Global Theorem 1′. -/
def Result : Prop :=
  ∃ J : D.UnramifiedData i (R.Vram i) (R.Vfund i) (R.extra i),
    J.sM = R.sM i ∧ J.Formulas ∧ (D.Products i → D.GlobalOne i → D.GlobalOnePrime i)

end StableLevels
end OrdinaryFamily.Solution.Levels

/-- Proposition 10.3 and Corollary 10.4 on a collection closed under
proper auxiliary groups, by induction with the smaller elliptic inputs.
The level identities are supplied by §8 and the coefficient deduction
by `OrdinaryPassageStatement`. -/
def OrdinaryLevelInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F}, A.Inputs → ∀ {U : A.Solution} {D : U.Levels}
    (R : D.StableLevels) (P : Set ↥A.settings),
    (∀ i ∈ P, R.LocalInputs i) →
    (∀ i ∈ P, ∀ e, let n := (A.system U.a).next i e
      n ∈ P ∧ D.Products n ∧ D.GlobalOne n) →
    ∀ i ∈ P, R.Result i

end Langlands.Stabilization.Geometric
