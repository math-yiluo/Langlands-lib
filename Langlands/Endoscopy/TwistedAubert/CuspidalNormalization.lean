import Langlands.Endoscopy.TwistedAubert.CuspidalReversal
import Langlands.Representation.Tensor.FiniteRegrouping

/-! # A common normalization of the tensor action for two opposite orders -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear HarmonicAnalysis Whittaker
universe u v w

namespace CuspidalWord
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n k : ℕ} (W : CuspidalWord.{u,v} D n k)

/-- The ordered shape of the word. -/
abbrev shape : BlockShape n := D.cuspidalShape W.label W.total

/-- The chosen representatives as a family of smooth representations. -/
abbrev blocks : letI := D.topology
    ∀ i, SmoothRep.{0,u,max u v} ℂ (GeneralLinear (W.shape.size i) E.Carrier) :=
  letI := D.topology
  fun i => (W.label i).representative.obj

/-- The external tensor product on the product Levi. -/
abbrev tensor : letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (W.shape.Levi E.Carrier) :=
  letI := D.topology
  FiniteTensor.externalSmoothObject W.blocks

/-- The canonical reversal of the tensor factors. -/
abbrev reverseTensor : letI := D.topology
    W.tensor ≃ₗ[ℂ] W.reverse.tensor :=
  letI := D.topology
  (FiniteTensor.reindexEquiv Fin.revPerm (fun i => (W.blocks i).representation)).toLinearEquiv

/-- Evaluation of a normalized section at the identity. -/
abbrev ev : letI := D.topology
    W.induced → W.tensor :=
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  fun f => Induction.eval (W.shape.parabolic E.Carrier)
    (W.shape.inducingRepresentation (D.leviHalfCharacter W.shape) W.tensor.representation) f 1

end CuspidalWord

set_option maxHeartbeats 800000 in
/-- One tensor action gives Whittaker normalization in both orders of a paired word. -/
def CuspidalNormalizationStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {K : Type w} [Field K]
    [Algebra K E.Carrier] (σ : E.Carrier ≃ₐ[K] E.Carrier) (hσ : σ * σ = 1)
    {n k : ℕ} (_hn : 0 < n) (W : CuspidalWord.{u,v} E.canonicalTopologicalData n k),
    (∀ i j, (W.label i).rank = (W.label j).rank) → W.Paired σ hσ →
    letI := E.canonicalTopologicalData.topology
    ∀ (ψ : UnitaryAdditiveCharacter E.Carrier), (∀ x, ψ (σ x) = ψ x) →
    let θ := glTwist σ n hσ
    let N := upperUnipotent n E.Carrier
    let χ := entrywiseCharacter ψ.complex n
    let R := W.reverseTensor
    ∃ A : W.tensor ≃ₗ[ℂ] W.tensor,
      (∀ m m' : W.shape.Levi E.Carrier,
        θ (W.shape.leviEmbedding E.Carrier m) = W.shape.leviEmbedding E.Carrier m' →
        ∀ v, A (W.tensor.representation m v) = W.tensor.representation m' (A v)) ∧
      (∀ S : W.induced ≃ₗ[ℂ] W.induced,
        (∀ g v, S (W.induced.representation g v) = W.induced.representation (θ g) (S v)) →
        (∀ f, W.ev (S f) = A (W.ev f)) →
        ∀ ℓ : functionals N χ W.induced.representation, ∀ v, ℓ.val (S v) = ℓ.val v) ∧
      (∀ T : W.reverse.induced ≃ₗ[ℂ] W.reverse.induced,
        (∀ g v, T (W.reverse.induced.representation g v) =
          W.reverse.induced.representation (θ g) (T v)) →
        (∀ f, W.reverse.ev (T f) = R (A (R.symm (W.reverse.ev f)))) →
        ∀ ℓ : functionals N χ W.reverse.induced.representation, ∀ v, ℓ.val (T v) = ℓ.val v)

end Langlands.Endoscopy.TwistedAubert
