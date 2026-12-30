import Langlands.Endoscopy.Classification.LateLowerClasses

/-! # Stable formulas before relabelling and the lifts of a proper product -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical TensorProduct
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open HeckeSpectrum
universe u v w b i

namespace Late
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {R : HeckeRanks F K A}

/-- The lower stable formula in the parameter coordinates of the lower group,
before the embedding twist for the product. -/
def LowerTerms.Induction {L : HeckeLower R N} (T : LowerTerms.{u,v} L) : Prop :=
  ∀ φ : LinearParameters A L.n, L.G.P.t φ = L.t → L.G.P.c φ = L.c →
    Elliptic A φ.val.val → ∀ f : L.SymmetricTests,
      L.G.P.form L.G.T.transfer.val L.G.stable φ ⟨f.val, f.property.1⟩ =
        ∑ a, (T.order a : ℂ)⁻¹ * (T.sign a * T.transfer a f)

namespace ProductFibre
variable {P : HeckeParameter Z K A N} {ψ : LinearParameters A N} (Q : ProductFibre P R ψ)

abbrev Selected := {i // Q.Fits i}

/-- Read off the two labels of a product lift. Within each such fibre use
the pair of lower lifts. The set of fitting classes is not assumed finite. -/
structure LiftFibres {J : Type b} (order : J → ℕ) (sign value : J → ℂ) where
  label : J → Q.Selected
  L : ∀ i : Q.Selected, LowerTerms.{u,v} (Q.left i.val)
  M : ∀ i : Q.Selected, LowerTerms.{u,w} (Q.right i.val)
  left : ∀ i, (L i).Induction
  right : ∀ i, (M i).Induction
  lift : ∀ i, (L i).Lift × (M i).Lift ≃ {j // label j = i}
  orders : ∀ i a b, order (lift i (a,b)).val = (L i).order a * (M i).order b
  signs : ∀ i a b, sign (lift i (a,b)).val = (L i).sign a * (M i).sign b
  values : ∀ i a b, value (lift i (a,b)).val = (L i).pair (M i) a b (Q.tests i.val)

end ProductFibre
end Late

/-- Build the proper stable input at the composite Hecke embedding, including
the finite dictionary and the sum of lower terms on the transferred test. -/
def LateLowerLiftsStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Z X : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) (ψ : LinearParameters A N),
    R.Below N → P.Separates → Function.Injective P.c → Elliptic A ψ.val.val →
    ∀ {I : Type i} (H : HeckeSystem X I) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
      (C' : ℝ → H.Classes) (e : I) (σ : HeckeData.Symmetries F (H.Y e).G)
      (D : Late.ClassProduct P R (P.t ψ) (P.c ψ) (Y := H.Y e) σ
        (q ∘ (H.M e).T.transfer.val) (C' (P.t ψ) e))
      (f : (H.Y e).D.space) (hf : f.val ∈ (H.Y e).D.symmetric σ)
      {J : Type b} [Fintype J] (order : J → ℕ) (sign value : J → ℂ),
      let Q := D.fibre (ψ := ψ) ⟨f.val,hf⟩
      Q.LiftFibres.{u,v,w,b} order sign value →
      (Nonempty (Q.Dictionary.{u,v,w,b} order sign value) ∧ HasSum Q.term (H.contribution P q C' ψ e f)) ∧
        H.contribution P q C' ψ e f = ∑ p, (order p : ℂ)⁻¹ * (sign p * value p)

end Langlands.Endoscopy.Classification
