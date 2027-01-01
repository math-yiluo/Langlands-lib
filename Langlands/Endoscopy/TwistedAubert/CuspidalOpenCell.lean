import Langlands.Endoscopy.TwistedAubert.CuspidalNormalization
import Langlands.Endoscopy.TwistedAubert.CuspidalTop
import Langlands.Representation.Geometric.ClosedSubgroupDefinitions
import Langlands.Group.GL.ReverseBlocks

/-! # The open-cell map into a symmetric term of the GL complex -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Aubert Aubert.ActualCutComplex
universe u v w

namespace CuspidalWord
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    {n k : ℕ} (W : CuspidalWord.{u,v} D n k)

/-- A section supported on the open double coset for a symmetric shape. -/
abbrev OpenSupport : letI := D.topology
    W.induced → Prop :=
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  let B := W.shape
  let P := B.parabolic E.Carrier
  fun y => ∀ x, Induction.eval P
    (B.inducingRepresentation (D.leviHalfCharacter B) W.tensor.representation) y x ≠ 0 →
    Induction.quotientMap P x ∈ Geometric.cosetOrbit P P (B.reverseMatrix E.Carrier)

/-- The Jacquet values of a section in the term at the cuts of the word
can be represented pointwise by sections supported on the open cell. -/
abbrev OpenValues : letI := D.topology
    (diagram D W.induced.representation).Obj W.shape.cuts → Prop :=
  letI := D.topology
  let C := ActualCutComplex.shape W.shape.cuts
  fun f => ∀ g, ∃ y : W.induced, W.OpenSupport y ∧
    Induction.eval (C.parabolic E.Carrier) (Transition.inducing D C W.induced.representation) f g =
      C.jacquetMk W.induced.representation y

end CuspidalWord

set_option maxHeartbeats 1200000 in
/-- Reversed induction maps equivariantly for the unsigned action into the
symmetric term, covering the sections with open-cell Jacquet values. -/
def CuspidalOpenCellStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {K : Type w} [Field K]
    [Algebra K E.Carrier] (σ : E.Carrier ≃ₐ[K] E.Carrier) (hσ : σ * σ = 1)
    {n k : ℕ} (_hn : 0 < n) (W : CuspidalWord.{u,v} E.canonicalTopologicalData n k),
    W.shape.reverse = W.shape →
    let D := E.canonicalTopologicalData
    letI := D.topology
    let θ := glTwist σ n hσ
    let R := W.reverseTensor
    ∀ (hc : Continuous σ) (hI : W.induced.HasFiniteLength)
      (A : W.tensor ≃ₗ[ℂ] W.tensor),
      (∀ m m' : W.shape.Levi E.Carrier,
        θ (W.shape.leviEmbedding E.Carrier m) = W.shape.leviEmbedding E.Carrier m' →
        ∀ v, A (W.tensor.representation m v) = W.tensor.representation m' (A v)) →
      ∀ (S : W.induced ≃ₗ[ℂ] W.induced)
        (hs : ∀ g v, S (W.induced.representation g v) = W.induced.representation (θ g) (S v)),
        (∀ f, W.ev (S f) = A (W.ev f)) →
      ∀ (T : W.reverse.induced ≃ₗ[ℂ] W.reverse.induced),
        (∀ g v, T (W.reverse.induced.representation g v) =
          W.reverse.induced.representation (θ g) (T v)) →
        (∀ f, W.reverse.ev (T f) = R (A (R.symm (W.reverse.ev f)))) →
        let Z := GLComplex.pinned.{w,u,v} D σ hσ n hc W.induced hI S hs
        ∃ j : W.reverse.induced.representation.IntertwiningMap (Z.termRep W.shape.cuts),
          (∀ v, Z.onTerm W.shape (j v) = j (T v)) ∧
          ∀ f, W.OpenValues f → ∃ v, j v = f

end Langlands.Endoscopy.TwistedAubert
