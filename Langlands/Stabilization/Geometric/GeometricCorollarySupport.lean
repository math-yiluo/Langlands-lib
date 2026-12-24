import Langlands.Stabilization.Geometric.GeometricCorollary
import Langlands.Stabilization.Geometric.ProductAdmissibility

/-!
# The passage from Global Theorem 1 to 1′ with the support of products

`GeometricCorollaryStatement` takes the admissibility of the products `γ × k` and `δ × ℓ` at
all large sets of places as fields `largeΓ` and `largeΔ` of its inputs. Here these fields are
replaced by the restriction property `CoefficientCase.Enlargement.ProductSupport` of the
semisimple classes of the products, which is Arthur's description of the product of a basis
element on `V` with a bounded class of `G^V_S` (J. Arthur, *A stable trace formula I. General
expansions* (2002), §2, p. 31, and §8, pp. 108–109). The admissibility of products at large
sets of places then follows from `ProductAdmissibilityStatement`.
-/

noncomputable section

open Langlands.Global Filter

universe u v w r s

namespace Langlands.Stabilization.Geometric

namespace OrbitalLevis

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {L : OrbitalLevis A} (O : L.OrdinaryData)

/-- The fields of `OrdinaryData.ComparisonInputs` other than `largeΓ` and `largeΔ`, together
with the restriction property of the semisimple classes of products, for the group and for
every proper Levi subgroup, at all sufficiently large sets of places. -/
structure OrdinaryData.SupportInputs (Vram Vfund : Finset (Place F)) where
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
  support : ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (O.X S h).full.ProductSupport ∧ ∀ j, ((O.X S h).sub j).ProductSupport

/-- The assertion `OrdinaryData.FormulasOnParts` for these inputs: both coefficient formulas
with one threshold on each semisimple part. It involves the inputs only through `sM` and
`quasi`. -/
def OrdinaryData.SupportInputs.FormulasOnParts {Vram Vfund : Finset (Place F)}
    (H : O.SupportInputs.{u,v,w,r,s} Vram Vfund) : Prop :=
  ∀ p : A.ζ.Part A.V, ∀ᶠ S in atTop, ∀ h : A.V ⊆ S,
    (∀ j, (⟨p, j⟩ : A.D.Γ) ∈ L.ΓE → (O.X S h).EndoscopicFormulaAt O.W ⟨p, j⟩) ∧
    ∀ hG : A.G.toMultipleGroup.IsQuasiSplit, ∀ d, (⟨p, d⟩ : A.D.ΔE) ∈ L.ΔE →
      (O.X S h).StableFormulaAt O.W hG (H.quasi hG) (H.sM S h) ⟨p, d⟩

end OrbitalLevis

/-- Corollary 10.4 and the corresponding assertions on forms and their parts, as in
`GeometricCorollaryStatement`, with the restriction property of the semisimple classes of
products at large sets of places in place of the admissibility of products. -/
def GeometricCorollarySupportStatement : Prop :=
  EndoscopicLevelFormsStatement.{u,v,w,r} →
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    (C : CoefficientSystem.{u,v,w,r} F) (b : ∀ i, C.Lower i)
    (L : ∀ i, OrbitalLevis (C.problem i (b i))) (O : ∀ i, (L i).OrdinaryData),
    C.Inputs → C.IsSolution b →
    (∀ i e, (L i).InductionTransfer e (L (C.next i e))) →
    ∀ (i : ↥C.settings) (Vram Vfund : Finset (Place F)), Vram ∪ Vfund ⊆ i.val.V →
    ∀ H : (O i).SupportInputs.{u,v,w,r,s} Vram Vfund,
      H.FormulasOnParts ∧ (L i).OrbitalComparison ∧
      (C.families i (b i)).FormsAgree .orbital ∧
      (∀ h, (C.families i (b i)).ResidualStable .orbital h) ∧
      ∀ p, OrbitalLevis.PartComparison (C.problem i (b i)) p

end Langlands.Stabilization.Geometric
