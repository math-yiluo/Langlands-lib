import Langlands.Endoscopy.Classification.LateCutFactors
import Langlands.Endoscopy.Classification.LateSimpleIsolation

/-! # The proper product input at a parameter given by global blocks -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped Classical TensorProduct
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global

namespace Langlands.Endoscopy.Classification
open HeckeSpectrum GlobalPacket Packet
universe u v w b i

namespace Late
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F}
    {R : HeckeRanks F K A}

/-- Lifts of a single lower label, in the coordinates before the embedding twist. -/
structure LowerBlocks (L : HeckeLower R N) (c : K ≃+* K) where
  Lift : Type v
  [finite : Fintype Lift]
  embed : CuspidalEmbedding c A
  blocks : Lift → Blocks c
  rank : ∀ a, degree (blocks a).sum = L.n
  radius : ∀ a, L.G.P.t (embed.parameter (blocks a) (rank a)) = L.t
  class_eq : ∀ a, L.G.P.c (embed.parameter (blocks a) (rank a)) = L.c
  roots : ∀ a, PairFactors (blocks a)
  signs : ∀ a, (roots a).Signs
  transfer : Lift → L.SymmetricTests →ₗ[ℂ] ℂ

attribute [instance] LowerBlocks.finite

namespace LowerBlocks
variable {c : K ≃+* K} {L : HeckeLower R N} (D : LowerBlocks.{u,v} L c) (k : ECR.Kind)

def terms : LowerTerms.{u,v} L where
  Lift := D.Lift
  order a := Nat.card (components (D.blocks a) k)
  sign a := (D.signs a).epsilon (arthur (D.blocks a) k).val
  transfer := D.transfer

/-- At an occupied label use the stable formula at one representative.
An empty lower packet contributes zero on symmetric tests. -/
def Stable : Prop :=
  (IsEmpty D.Lift ∧ L.stableValue = 0) ∨
  ∃ a : D.Lift, ∀ f : L.SymmetricTests,
    L.G.P.form L.G.T.transfer.val L.G.stable (D.embed.parameter (D.blocks a) (D.rank a))
      ⟨f.val, f.property.1⟩ = ∑ b, ((D.terms k).order b : ℂ)⁻¹ *
        ((D.terms k).sign b * D.transfer b f)

end LowerBlocks

/-- Match each product lift to its two lower lifts. The label and test data
are specified separately from the cut and the pair factors. -/
structure ProductFibre.CutLifts {P : HeckeParameter Z K A N} {c : K ≃+* K}
    {s : Blocks c} {k : ECR.Kind} {j : CuspidalEmbedding c A} {hd : degree s.sum = N}
    (Q : ProductFibre P R (j.parameter s hd)) (T : PairFactors s)
    {J : Type b} (cut : J → blockCuts s k) (value : J → ℂ) where
  label : J → Q.Selected
  L : ∀ i : Q.Selected, LowerBlocks.{u,v} (Q.left i.val) c
  M : ∀ i : Q.Selected, LowerBlocks.{u,w} (Q.right i.val) c
  left : ∀ i, (L i).Stable k
  right : ∀ i, (M i).Stable (minusKind k)
  lift : ∀ i, (L i).Lift × (M i).Lift ≃ {p // label p = i}
  plus : ∀ i a b, CutSide (cut (lift i (a,b)).val) 0 j
    ((L i).embed.relabel (Q.left i.val).τ) T ((L i).roots a)
  minus : ∀ i a b, CutSide (cut (lift i (a,b)).val) 1 j
    ((M i).embed.relabel (Q.right i.val).τ) T ((M i).roots b)
  values : ∀ i a b, value (lift i (a,b)).val =
    ((L i).terms k).pair ((M i).terms (minusKind k)) a b (Q.tests i.val)

end Late

/-- The product input with the order and sign of the actual ordered cut. -/
def LateCutValuesStatement : Prop :=
  ∀ {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    [CompactSpace (AdeleQuotient K)] {A : CuspidalData.{u}} {N : ℕ} {Z X : HeckeStage F}
    (P : HeckeParameter Z K A N) (R : HeckeRanks F K A) {c : K ≃+* K}
    (j : Late.CuspidalEmbedding c A) (s : Blocks c) (hd : degree s.sum = N)
    (k : ECR.Kind) (T : PairFactors s), P.Separates → Function.Injective P.c →
    ∀ {I : Type i} (H : HeckeSystem X I) (q : ↥(X.U.CA X.D) → Z.U.CA Z.D)
      (C' : ℝ → H.Classes) (e : I) (f : (H.Y e).D.space) (σ : HeckeData.Symmetries F (H.Y e).G),
      let ψ := j.parameter s hd
      ∀ (D : Late.ClassProduct P R (P.t ψ) (P.c ψ) (Y := H.Y e) σ
        (q ∘ (H.M e).T.transfer.val) (C' (P.t ψ) e))
        (hf : f.val ∈ (H.Y e).D.symmetric σ) {J : Type b} (cut : J → Late.blockCuts s k)
        (value : J → ℂ),
        (D.fibre (ψ := ψ) ⟨f.val,hf⟩).CutLifts.{u,v,w,b} T cut value →
        Late.ProperValue.{u,v,w,b,i} P R ψ H q C' e f σ (fun p => Late.cutOrder (cut p))
          (fun p => parityCharacter (Late.splitParity T (cut p).val)) value

end Langlands.Endoscopy.Classification
