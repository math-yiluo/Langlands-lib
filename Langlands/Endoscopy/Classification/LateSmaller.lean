import Langlands.Stabilization.Global.HeckeSimpleForms

/-! # Proper stable products from smaller Hecke fibres -/

noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
namespace Late
universe u v w b

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {R : HeckeRanks F K A}

/-- The single-test data of the factorization of a proper product at a
specified ambient parameter. The set of pairs need not be finite. -/
structure ProductFibre (P : HeckeParameter Z K A N) (R : HeckeRanks F K A)
    (ψ : LinearParameters A N) where
  I : Type
  left : I → HeckeLower R N
  right : I → HeckeLower R N
  tests : ∀ i, (left i).SymmetricTests ⊗[ℂ] (right i).SymmetricTests
  rank : ∀ i, (left i).n + (right i).n = N
  reads : ∀ i, ∀ s ∈ (left i).summands, ∀ r ∈ (right i).summands,
    P.Reads (P.t ψ) (P.c ψ) (fun k => P.arch s k + P.arch r k) (fun w => P.poly s w * P.poly r w)

/-- Individual terms of the lower stable formula, including all lifts. -/
structure LowerTerms (L : HeckeLower R N) where
  Lift : Type v
  [finite : Fintype Lift]
  order : Lift → ℕ
  sign : Lift → ℂ
  transfer : Lift → L.SymmetricTests →ₗ[ℂ] ℂ

attribute [instance] LowerTerms.finite

namespace LowerTerms
variable {L M : HeckeLower R N} (D : LowerTerms.{u,v} L)

def Formula : Prop := ∀ s ∈ L.summands, Elliptic A s → ∀ f,
  L.stableValue f = ∑ a, (D.order a : ℂ)⁻¹ * (D.sign a * D.transfer a f)

def pair (H : LowerTerms.{u,w} M) (a : D.Lift) (b : H.Lift) :
    L.SymmetricTests ⊗[ℂ] M.SymmetricTests →ₗ[ℂ] ℂ :=
  (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map (D.transfer a) (H.transfer b))

end LowerTerms

namespace ProductFibre
variable {P : HeckeParameter Z K A N} {ψ : LinearParameters A N} (D : ProductFibre P R ψ)

def term (i : D.I) : ℂ := (D.left i).pairing (D.right i) (D.tests i)

def Fits (i : D.I) : Prop := ∃ s ∈ (D.left i).summands, ∃ r ∈ (D.right i).summands,
  ψ.val.val = s + r

/-- The contributing lower pairs, their stable formulas, and the dictionary
from pairs of lifts to lifts on the proper product datum. -/
structure Dictionary {J : Type b} (order : J → ℕ) (sign value : J → ℂ) where
  selected : Finset D.I
  selects : ∀ i, i ∈ selected ↔ D.Fits i
  L : ∀ i : selected, LowerTerms.{u,v} (D.left i.val)
  M : ∀ i : selected, LowerTerms.{u,w} (D.right i.val)
  formulaL : ∀ i, (L i).Formula
  formulaM : ∀ i, (M i).Formula
  lifts : (Σ i, (L i).Lift × (M i).Lift) ≃ J
  orders : ∀ i a b, order (lifts ⟨i,a,b⟩) = (L i).order a * (M i).order b
  signs : ∀ i a b, sign (lifts ⟨i,a,b⟩) = (L i).sign a * (M i).sign b
  values : ∀ i a b, value (lifts ⟨i,a,b⟩) = (L i).pair (M i) a b (D.tests i.val)

end ProductFibre
end Late

universe u v w b

/-- Lower-degree support and separation cut the product expansion down to
the decompositions of the ambient parameter. Induction on the two factors
then gives the sum over lifts, before multiplication by the datum weight. -/
def LateSmallerStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} (P : HeckeParameter Z K A N)
    (R : HeckeRanks F K A) (ψ : LinearParameters A N), R.Below N → P.Separates →
    Function.Injective P.c → Elliptic A ψ.val.val → ∀ D : Late.ProductFibre P R ψ,
    (∀ i, D.term i ≠ 0 → D.Fits i) ∧
    ∀ {J : Type b} [Fintype J] (order : J → ℕ) (sign value : J → ℂ),
      D.Dictionary.{u,v,w,b} order sign value → ∀ V : ℂ, HasSum D.term V →
      V = ∑ p, (order p : ℂ)⁻¹ * (sign p * value p)

end Langlands.Endoscopy.Classification
