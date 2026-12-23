import Langlands.Stabilization.Geometric.LeviCoefficientFormula
import Langlands.Stabilization.Geometric.InvariantGeneration
import Langlands.Stabilization.Geometric.OrbitalGeneration

/-! # The geometric passage from Global Theorem 1 to Global Theorem 1′ -/

noncomputable section

open Langlands.Global Filter

universe u v w r s

namespace Langlands.Stabilization.Geometric

namespace OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} (L : OrbitalLevis A)

/-- Inputs on the ordinary side for each problem in the auxiliary recursion. -/
structure OrdinaryData where
  W : L.WeylOrders
  X : ∀ S, A.V ⊆ S → L.Level S
  restriction : ∀ j, (L.levi j).RestrictionLaws
  discrete : A.T.DiscreteIndices L.ΓE
  elliptic : ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, (X S h).full.EllipticInputs ∧
    ∀ j, ((X S h).sub j).EllipticInputs
  expansion : InvariantFormula W X

variable {L} (O : L.OrdinaryData)

/-- Local, smaller-group and elliptic hypotheses on the group being compared.
The elliptic comparisons are on admissible indices at the enlarged sets. -/
structure OrdinaryData.ComparisonInputs (Vram Vfund : Finset (Place F)) where
  sM : ∀ S (h : A.V ⊆ S) j, ((O.X S h).sub j).I.Stable → ℂ
  quasi : A.G.toMultipleGroup.IsQuasiSplit → ∀ j, (L.levi j).M.G.toMultipleGroup.IsQuasiSplit
  variation : A.D.LocalVariation .orbital
  discrete : A.T.DiscreteIndices L.ΔE
  level : ∀ f : A.T.space, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (∀ v ∈ S \ A.V, v ∉ Vram ∧ v ∉ Vfund) →
    Nonempty ((O.X S h).CoefficientInputs.{u,v,w,r,s} O.W f (sM S h))
  global : ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (O.X S h).full.C.EllipticComparison ∧
    (∀ j, ((O.X S h).sub j).C.EllipticComparison) ∧
    ∀ d l, (O.X S h).full.I.productE d l ∈ (O.X S h).full.D.Δ → d ∈ A.D.Δ
  largeΓ : ∀ γ ∈ L.ΓE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (∀ k, (O.X S h).full.I.product γ k ∈ (O.X S h).full.C.ΓEell →
      (O.X S h).full.D.admissibleΓ ((O.X S h).full.I.product γ k)) ∧
    ∀ j μ, (L.levi j).resΓ γ μ ≠ 0 → ∀ k,
      ((O.X S h).sub j).I.product μ k ∈ ((O.X S h).sub j).C.ΓEell →
      ((O.X S h).sub j).D.admissibleΓ (((O.X S h).sub j).I.product μ k)
  largeΔ : ∀ δ ∈ L.ΔE, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S, ∀ l,
    (O.X S h).full.I.productE δ l ∈ (O.X S h).full.C.ΔEell →
    (O.X S h).full.D.admissibleΔE ((O.X S h).full.I.productE δ l)

/-- Equality and stability on the indicated stable semisimple part. The last
line is the vanishing on the full basis, including indices outside `L.ΔE`. -/
def PartComparison (A : CoefficientCase.{u,v,w,r} F) (p : A.ζ.Part A.V) : Prop :=
  (A.D.A p).repr.symm (A.C.endoscopicCoordinates .orbital p) = A.C.invariantBlocks .orbital p ∧
  ∀ _h : A.G.toMultipleGroup.IsQuasiSplit,
    A.D.stablyNull ≤ LinearMap.ker (A.C.invariantBlocks .orbital p - A.C.properSum .orbital p).val ∧
    ∀ d : A.D.delta p, (⟨p, d⟩ : A.D.ΔE) ∉ A.D.Δ → A.C.residualCoordinates .orbital p d = 0

/-- Both coefficient formulas with one threshold on each semisimple part. -/
def OrdinaryData.FormulasOnParts {Vram Vfund : Finset (Place F)}
    (H : O.ComparisonInputs.{u,v,w,r,s} Vram Vfund) : Prop :=
  ∀ p : A.ζ.Part A.V, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (∀ j, (⟨p, j⟩ : A.D.Γ) ∈ L.ΓE → (O.X S h).EndoscopicFormulaAt O.W ⟨p, j⟩) ∧
    ∀ hG : A.G.toMultipleGroup.IsQuasiSplit, ∀ d, (⟨p, d⟩ : A.D.ΔE) ∈ L.ΔE →
      (O.X S h).StableFormulaAt O.W hG (H.quasi hG) (H.sM S h) ⟨p, d⟩

end OrbitalLevis

/-- Corollary 10.4 and the corresponding assertions on forms and their parts.
The ordinary expansion and induction-transfer compatibility are imposed
throughout the auxiliary recursion. Global Theorem 1 is used at large sets
of places for the chosen group and its proper Levi subgroups. -/
def GeometricCorollaryStatement : Prop :=
  EndoscopicLevelFormsStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    (C : CoefficientSystem.{u,v,w,r} F) (b : ∀ i, C.Lower i)
    (L : ∀ i, OrbitalLevis (C.problem i (b i))) (O : ∀ i, (L i).OrdinaryData),
    C.Inputs → C.IsSolution b →
    (∀ i e, (L i).InductionTransfer e (L (C.next i e))) →
    ∀ (i : ↥C.settings) (Vram Vfund : Finset (Place F)), Vram ∪ Vfund ⊆ i.val.V →
    ∀ H : (O i).ComparisonInputs.{u,v,w,r,s} Vram Vfund,
      (O i).FormulasOnParts H ∧ (L i).OrbitalComparison ∧
      (C.families i (b i)).FormsAgree .orbital ∧
      (∀ h, (C.families i (b i)).ResidualStable .orbital h) ∧
      ∀ p, OrbitalLevis.PartComparison (C.problem i (b i)) p

end Langlands.Stabilization.Geometric
