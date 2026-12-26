import Langlands.Stabilization.Geometric.LeviCoefficientFormula

/-! # From geometric coefficient expansions to the differences of forms in §10 -/

noncomputable section

open Langlands.Global Filter

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace OrbitalLevis.Level

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {L : OrbitalLevis A}
    (X : L.Level S) (f : A.T.space)

/-- Support and product conditions for evaluating the level difference at `f`. -/
structure EvaluationInputs : Prop where
  original : A.C.FormSupport .orbital
  enlarged : X.full.C.FormSupport .elliptic
  elliptic : X.full.C.EllipticInputs
  coverage : X.full.ProductCoverage X.unit f
  fullΓ : X.full.I.ellipticPreimage X.full.C ⊆ L.ΓE
  fullΔ : X.full.I.stablePreimage X.full.C ⊆ L.ΔE

/-- Support, elliptic induction and admissibility at each proper Levi for
summing (10.11) on constant terms. -/
structure StableInputs (t : ∀ j, (L.levi j).M.T.space)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ) : Prop where
  elliptic : ∀ j, (X.sub j).C.EllipticInputs
  preimage : ∀ j, (X.sub j).I.stablePreimage (X.sub j).C ⊆ (L.levi j).M.C.ΔEell
  stable : ∀ j d l, (X.sub j).I.productE d l ∈ (X.sub j).D.Δ → d ∈ (L.levi j).M.D.Δ
  smaller : ∀ j h, ∀ x ∈ (X.sub j).C.ΔEell, (X.sub j).D.admissibleΔE x →
    x ∉ (X.sub j).C.Δell → (X.sub j).C.bEll h x = 0
  large : ∀ j, (X.sub j).StableLarge (t j) (sM j)

end OrbitalLevis.Level

/-- Evaluate (2.8) on the ambient group and (10.11) when applied inductively
on a quasi-split group. The thresholds depend on the test and work for all
choices of its constant terms satisfying the displayed hypotheses. -/
def LevelEvaluationStatement : Prop :=
  LevelFormsStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {L : OrbitalLevis A}
    (W : L.WeylOrders) (X : ∀ S, A.V ⊆ S → L.Level S),
    (∀ j, (L.levi j).RestrictionLaws) → A.C.Covers .orbital L.ΓE L.ΔE →
    (A.T.DiscreteIndices L.ΓE → OrbitalLevis.InvariantFormula W X →
      ∀ f : A.T.space, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).EvaluationInputs f → (∀ j, ((X S h).sub j).EllipticInputs) →
      ∀ t : ∀ j, (L.levi j).M.T.space, (∀ j, (L.levi j).constantTerm f (t j)) →
      (∀ j, (Function.support fun μ => ((X S h).sub j).row ((X S h).r j) μ *
        (L.levi j).M.D.invariant μ (t j)).Finite) ∧
      (X S h).full.invariantGap (X S h).unit f = (X S h).invariantProper W t) ∧
    (A.T.DiscreteIndices L.ΔE → ∀ (hG : A.G.toMultipleGroup.IsQuasiSplit)
      (hM : ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
      (sM : ∀ S (h : A.V ⊆ S) j, ((X S h).sub j).I.Stable → ℂ),
      (∀ δ ∈ L.ΔE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
        (X S h).StableFormulaAt W hG hM (sM S h) δ) →
      ∀ f : A.T.space, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (X S h).EvaluationInputs f →
      ∀ t : ∀ j, (L.levi j).M.T.space, (∀ j, (L.levi j).constantTerm f (t j)) →
      (X S h).StableInputs t (sM S h) →
      (∀ j, (Function.support fun ν => ((X S h).sub j).I.leviStableCoefficient
        ((X S h).sub j).C (hM j) (sM S h j) ν * (L.levi j).M.D.endoscopic ν (t j)).Finite) ∧
      (X S h).full.stableGap (X S h).unit hG f = (X S h).stableProper W t hM (sM S h))

end Langlands.Stabilization.Geometric
