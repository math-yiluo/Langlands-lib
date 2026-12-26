import Langlands.Stabilization.Geometric.OrdinaryLevels
import Langlands.Stabilization.Geometric.GeometricCorollarySupport

/-! # From elliptic to ordinary geometric coefficients -/

noncomputable section

open Langlands.Global Filter
open scoped Classical

namespace Langlands.Stabilization.Geometric

open GeometricRange

namespace OrdinaryFamily.Solution.Levels

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F} {U : A.Solution} (D : U.Levels) (i : ↥A.settings)

/-- Unramified and smaller-group data in the calculation of (10.12).
`extra` records places where these inputs hold even though a usual
exception may apply. The standard range takes `extra = ∅`. -/
structure UnramifiedData (Vram Vfund extra : Finset (Place F)) where
  sM : ∀ S (h : i.val.V ⊆ S) j, ((D.X i S h).sub j).I.Stable → ℂ
  quasi : i.val.G.toMultipleGroup.IsQuasiSplit → ∀ j, ((D.L i).levi j).M.G.toMultipleGroup.IsQuasiSplit
  discrete : i.val.T.DiscreteIndices (D.L i).ΔE
  level : ∀ f : i.val.T.space, ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
    (∀ v ∈ S \ i.val.V, (v ∉ Vram ∧ v ∉ Vfund) ∨ v ∈ extra) →
    Nonempty ((D.X i S h).CoefficientInputs.{0,0,0,0,0} (D.W i) f (sM S h))

variable {D i} {Vram Vfund extra : Finset (Place F)} (R : D.UnramifiedData i Vram Vfund extra)

/-- Proposition 10.3 with a simultaneous threshold in each part.
Outside the stable domain it is the *difference* that vanishes. -/
def UnramifiedData.Formulas : Prop :=
  (D.L i).EndoscopicFormula (D.W i) (D.X i) R.sM R.quasi ∧
  ∀ p : i.val.ζ.Part i.val.V, ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
    (∀ j, (⟨p,j⟩ : i.val.D.Γ) ∈ (D.L i).ΓE →
      (D.X i S h).EndoscopicFormulaAt (D.W i) ⟨p,j⟩) ∧
    ∀ hG : i.val.G.toMultipleGroup.IsQuasiSplit, ∀ d, (⟨p,d⟩ : i.val.D.ΔE) ∈ (D.L i).ΔE →
      (D.X i S h).StableFormulaAt (D.W i) hG (R.quasi hG) (R.sM S h) ⟨p,d⟩ ∧
      ((⟨p,d⟩ : i.val.D.ΔE) ∉ (D.L i).Δ →
        (U.problem i).C.b hG ⟨p,d⟩ - (D.X i S h).fullStableRow hG ⟨p,d⟩ = 0)

variable (D i)

/-- The restriction of products on the original places and preservation
of the stable first factor on the full group. -/
def Products : Prop :=
  ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
    (D.X i S h).full.ProductSupport ∧ (∀ j, ((D.X i S h).sub j).ProductSupport) ∧
    ∀ d l, (D.X i S h).full.I.productE d l ∈ (D.X i S h).full.D.Δ → d ∈ i.val.D.Δ

/-- Elliptic Global Theorem 1 on the group and its proper Levi subgroups
at sufficiently large sets containing the original places. -/
def GlobalOne : Prop :=
  ∀ᶠ S in atTop, ∀ h : i.val.V ⊆ S,
    (D.X i S h).full.C.EllipticComparison ∧ ∀ j, ((D.X i S h).sub j).C.EllipticComparison

/-- Global Theorem 1′, the geometric forms and the restriction to each
stable semisimple part. -/
def GlobalOnePrime : Prop :=
  (D.L i).OrbitalComparison ∧
  (U.problem i).C.FormsAgree orbital ∧
  (∀ f : ↥(orbital.tests i.val.T),
    (U.problem i).C.endoscopicForm orbital f.val = A.form i orbital (Or.inl rfl) f) ∧
  (∀ h, (U.problem i).C.ResidualStable orbital h) ∧
  ∀ p, OrbitalLevis.PartComparison (U.problem i) p

end OrdinaryFamily.Solution.Levels

/-- The geometric passage in §10. The elliptic comparisons for the group
are needed only in the second conclusion. -/
def OrdinaryPassageStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F}, A.Inputs → ∀ {U : A.Solution} (D : U.Levels) (i : ↥A.settings)
    (Vram Vfund extra : Finset (Place F)), Vram ∪ Vfund ⊆ i.val.V ∪ extra →
    ∀ R : D.UnramifiedData i Vram Vfund extra,
      R.Formulas ∧ (D.Products i → D.GlobalOne i → D.GlobalOnePrime i)

end Langlands.Stabilization.Geometric
