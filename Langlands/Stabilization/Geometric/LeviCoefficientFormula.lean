import Langlands.Stabilization.Geometric.LeviLevelComparison
import Langlands.Stabilization.Geometric.OrbitalSeparation

/-! Individual coefficients of the two geometric differences in Proposition 10.3. -/

noncomputable section

open Langlands.Global Filter

universe u v w r s

namespace Langlands.Stabilization.Geometric

namespace OrbitalLevis.Level

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {L : OrbitalLevis A}

/-- Product supports and the inputs to the comparison of forms at one test.
The proper Levi hypotheses refer to the entire extended elliptic sets. -/
structure CoefficientInputs (X : L.Level S) (W : L.WeylOrders) (f : A.T.space)
    (sM : ∀ j, (X.sub j).I.Stable → ℂ) where
  t : ∀ j, (L.levi j).M.T.space
  gap : X.GapData.{u,v,w,r,s} W t f sM
  elliptic : X.full.C.EllipticInputs
  coverage : X.full.ProductCoverage X.unit f
  fullΓ : X.full.I.ellipticPreimage X.full.C ⊆ L.ΓE
  fullΔ : X.full.I.stablePreimage X.full.C ⊆ L.ΔE
  subΓ : ∀ j, (X.sub j).I.ellipticPreimage (X.sub j).C ⊆ (L.levi j).M.C.ΓEell
  subΔ : ∀ j, (X.sub j).I.stablePreimage (X.sub j).C ⊆ (L.levi j).M.C.ΔEell
  stable : ∀ j d l, (X.sub j).I.productE d l ∈ (X.sub j).D.Δ → d ∈ (L.levi j).M.D.Δ

end OrbitalLevis.Level

/-- Proposition 10.3 given the comparison inputs on each test and the level
form identities. The finite sets of ramified and exceptional places control
the availability of the inputs at the additional places. -/
def LeviCoefficientFormulaStatement : Prop :=
  EndoscopicLevelFormsStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {L : OrbitalLevis A}
    (W : L.WeylOrders) (X : ∀ S, A.V ⊆ S → L.Level S)
    (sM : ∀ S (h : A.V ⊆ S) j, ((X S h).sub j).I.Stable → ℂ)
    (hM : A.G.toMultipleGroup.IsQuasiSplit → ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit)
    (Vram Vfund : Finset (Place F)), Vram ∪ Vfund ⊆ A.V →
    A.D.LocalVariation .orbital → A.T.DiscreteIndices L.ΓE → A.T.DiscreteIndices L.ΔE →
    A.C.Covers .orbital L.ΓE L.ΔE →
    (∀ f : A.T.space, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
      (∀ v ∈ S \ A.V, v ∉ Vram ∧ v ∉ Vfund) →
      Nonempty ((X S h).CoefficientInputs.{u,v,w,r,s} W f (sM S h))) →
    L.EndoscopicFormula W X sM hM

end Langlands.Stabilization.Geometric
