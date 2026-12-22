import Langlands.Stabilization.Geometric.GeometricTrace
import Langlands.Stabilization.Geometric.LeviDatumRows

/-! # Geometric expansions on the proper Levi subgroups -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r s

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F]

/-- The sum in a row system with a different local value at each index. -/
def LeviRows.evaluate (Y : LeviRows.{r,u}) (V : ∀ d, Y.Index d → ℂ) : ℂ :=
  ∑ᶠ d, Y.weight d * ∑ᶠ i, Y.coeff d i * V d i

/-- The smaller-group expansions and the two orbit identifications on one
test. The function `gap` is the difference on each proper auxiliary group.
`Y` and `V` are the rows and stable local values at the proper Levis of `G`. -/
structure LeviComparison (G : GlobalKGroup F) {E : Type r} {M : Type u} (ι gap : E → ℂ)
    (a : M → ℂ) (Y : M → LeviRows.{r,u}) (V : ∀ j d, (Y j).Index d → ℂ) where
  D : LeviExtensionSum.{r,u,r,u} E
  C : LeviCorrespondence G D
  smaller : ∀ e, D.Prime e → ℂ
  expansion : ∀ e, gap e = ∑ᶠ i, D.primeRatio e i * smaller e i
  support : D.Supported
  pairs : D.PairClasses.{r,u,r,u,s} ι smaller
  formula : C.LocalFormula
  vanishing : C.VanishingInput
  classes : C.Classes.{u,r,u,r,u,u,s} a Y
  labels : G.toMultipleGroup.IsQuasiSplit → M ≃ D.Star
  ratio : ∀ h j, D.ratio (labels h j) = a j
  rows : ∀ h j, C.Transport (labels h j) (Y j)
  stable : ∀ h j d i, C.S (labels h j) d i =
    V j ((rows h j).datum d) ((rows h j).index d i)

/-- Combined comparison used for the two differences (10.6) and (10.12). -/
def LeviComparisonFormula : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {E : Type r} [Finite E] {M : Type u} (ι gap : E → ℂ) (a : M → ℂ)
    (Y : M → LeviRows.{r,u}) (V : ∀ j d, (Y j).Index d → ℂ),
    Nonempty (LeviComparison.{u,r,s} G ι gap a Y V) → (∀ j, (Y j).Supported) →
    (G.toMultipleGroup.IsQuasiSplit → ∀ j d,
      (Function.support fun i => (Y j).coeff d i * V j d i).Finite) ∧
    (∑ᶠ e, ι e * gap e) = (∑ᶠ j, a j * (Y j).sum) -
      if G.toMultipleGroup.IsQuasiSplit then ∑ᶠ j, a j * (Y j).evaluate (V j) else 0

variable {A : CoefficientCase.{u,v,w,r} F}

/-- Local weighted distributions in (10.3) and (10.4), with the ordinary
Levi embeddings and their central data supplied by `L`. -/
structure GeometricLeviExpansion (L : OrbitalLevis A) where
  inner : ∀ j, OrbitalLevis (L.levi j).M
  weyl : L.Index → LeviWeylAction.{s}
  quasiSplit : A.G.toMultipleGroup.IsQuasiSplit → ∀ j,
    (L.levi j).M.G.toMultipleGroup.IsQuasiSplit
  I : ∀ j, (L.levi j).M.D.Γ → A.T.space →ₗ[ℂ] ℂ
  S : ∀ j d, ((inner j).weightedRows 0).Index d → A.T.space →ₗ[ℂ] ℂ

namespace GeometricLeviExpansion

variable {L : OrbitalLevis A} (X : GeometricLeviExpansion.{u,v,w,r,s} L)

def ratio (j : L.Index) : ℂ := (X.weyl j).ratio

def rows (f : A.T.space) (j : L.Index) : LeviRows.{r,u} :=
  (X.inner j).weightedRows (fun γ => X.I j γ f)

def stableValue (f : A.T.space) (j : L.Index) (d : (X.rows f j).Datum)
    (i : (X.rows f j).Index d) : ℂ := X.S j d i f

/-- The right hand side of (10.3) with `|W₀ᴹ| / |W₀ᴳ|`. -/
def endoscopicSum (f : A.T.space) : ℂ :=
  ∑ᶠ j, X.ratio j * (X.inner j).endoscopicWeighted (fun γ => X.I j γ f)

/-- The full right hand side of (10.4). -/
def stableSum (f : A.T.space) : ℂ :=
  ∑ᶠ j, X.ratio j * (X.rows f j).evaluate (X.stableValue f j)

/-- The identity-datum expression (10.5). -/
def identitySum (h : A.G.toMultipleGroup.IsQuasiSplit) (f : A.T.space) : ℂ :=
  ∑ᶠ j, X.ratio j * ∑ᶠ δ : ↥(X.inner j).Δ,
    (L.levi j).M.C.b (X.quasiSplit h j) δ.val *
      X.S j (.inr ⟨X.quasiSplit h j⟩) δ f

/-- The local assertions of the remark after Theorem 10.1, including
stability of the distributions for the distinguished datum. -/
def StableLocal : Prop :=
  (∀ j d i, ∀ g ∈ A.D.stablyNull, X.S j d i g = 0) ∧
  ∀ j (e : (L.levi j).M.C.proper.reps.Index) i, X.S j (.inl ⟨e, trivial⟩) i = 0

/-- The invariant expansion and identifications (6.3), (6.5) in the
quasi-split case. `W` comprises ordinary invariant weighted values. -/
def InvariantInput (T : GeometricTrace A) (f : A.T.space) : Prop :=
  A.G.toMultipleGroup.IsQuasiSplit →
    (∀ j γ, (L.levi j).M.C.a γ ≠ 0 → γ ∈ (X.inner j).Γ) ∧
    ∃ W : ∀ j, (L.levi j).M.D.Γ → ℂ,
      (∀ j, ∀ γ ∈ (X.inner j).Γ, X.I j γ f = W j γ) ∧
      T.invariant f - A.C.invariantForm orbital f =
        ∑ᶠ j, X.ratio j * ∑ᶠ γ ∈ (X.inner j).Γ, (L.levi j).M.C.a γ * W j γ

/-- Inputs on one test. The comparison uses the matched smaller stable
traces, with their orbital forms subtracted. -/
def Inputs (T : GeometricTrace A) (f : A.T.space) : Prop :=
  A.C.FormSupport orbital ∧ A.C.proper.Matches ∧ X.InvariantInput T f ∧
  (∀ j, (X.inner j).WeightedInputs (fun γ => X.I j γ f)) ∧
  ∃ g : ∀ e, (A.C.proper.aux e).tests.space,
    (∀ e, (A.C.proper.aux e).Match f (g e)) ∧
    Nonempty (LeviComparison.{u,r,s} A.G (fun e => (A.C.proper.aux e).weight)
      (fun e => T.lowerValue e (g e) - A.C.lowerForm orbital e (g e))
      X.ratio (X.rows f) (X.stableValue f))

end GeometricLeviExpansion

/-- The common rearrangement, then Theorem 10.1 and its conditional
simplification, with finite support of the summands at every proper Levi. -/
def GeometricLeviExpansionStatement : Prop :=
  LeviComparisonFormula.{u,r,s} ∧
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A} (X : GeometricLeviExpansion.{u,v,w,r,s} L)
    (T : GeometricTrace A) (f : A.T.space), X.Inputs T f →
    (∀ j, (Function.support fun γ => (L.levi j).M.C.aEnd γ * X.I j γ f).Finite) ∧
    T.difference f = X.endoscopicSum f -
      (if A.G.toMultipleGroup.IsQuasiSplit then X.stableSum f else 0) ∧
    T.endoscopicDifference f = X.endoscopicSum f ∧
    ∀ h : A.G.toMultipleGroup.IsQuasiSplit,
      (∀ j d, (Function.support fun i =>
        (X.rows f j).coeff d i * X.stableValue f j d i).Finite) ∧
      T.residualDifference h f = X.stableSum f ∧
      (X.StableLocal → T.residualDifference h f = X.identitySum h f ∧
        ∀ g ∈ A.D.stablyNull, X.identitySum h g = 0)

end Langlands.Stabilization.Geometric
