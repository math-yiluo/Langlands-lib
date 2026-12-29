import Langlands.Endoscopy.TwistedAubert.GLTerminal
import Langlands.Representation.Whittaker.Algebraic
import Langlands.Representation.Whittaker.EntrywiseCharacter
import Langlands.Representation.Classification.LanglandsQuotients
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Reversal of a paired cuspidal induction on the signed cut complex -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear HarmonicAnalysis Whittaker PadicField.TopologicalData

universe u v w

/-- A list of cuspidal classes, with the rank of its induction. -/
structure CuspidalWord {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
    (D : E.TopologicalData) (n k : ℕ) where
  label : Fin k → D.CuspidalDatum.{max u v,u}
  total : ∑ i, (label i).rank = n

namespace CuspidalWord
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {D : E.TopologicalData} {n k : ℕ} (W : CuspidalWord.{u,v} D n k)

/-- Reverse the order without changing any individual label. -/
def reverse : CuspidalWord.{u,v} D n k where
  label i := W.label i.rev
  total := (Equiv.sum_comp Fin.revPerm (fun i => (W.label i).rank)).trans W.total

/-- Normalized parabolic induction of the chosen representatives, in list order. -/
abbrev induced : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier) :=
  letI := D.topology
  D.cuspidalProductInduced W.label W.total (fun i => (W.label i).representative)

/-- The opposite position carries the pullback by the pinned twist. -/
def Paired {K : Type w} [Field K] [Algebra K E.Carrier]
    (σ : E.Carrier ≃ₐ[K] E.Carrier) (hσ : σ * σ = 1) : Prop :=
  letI := D.topology
  ∀ i, ∃ h : (W.label i.rev).rank = (W.label i).rank,
    let A : SupercuspidalRep.{u,max u v} (F := E.Carrier) (n := (W.label i).rank) :=
      h ▸ (W.label i.rev).representative
    Nonempty (A.obj.representation.Equiv
      ((W.label i).representative.obj.representation.comp
        (glTwist σ (W.label i).rank hσ).toMonoidHom))

end CuspidalWord

/-- A twisted opposite-induction comparison for an even list of equal-rank cuspidals.
The two operators fix the Whittaker functionals on their respective inductions. The
orientation in degree `2*a-1` contributes the sign of reversal of those cuts. -/
def CuspidalReversalStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {K : Type w} [Field K]
    [Algebra K E.Carrier] (σ : E.Carrier ≃ₐ[K] E.Carrier) (hσ : σ * σ = 1)
    {n a : ℕ} (_hn : 0 < n) (_ha : 0 < a)
    (W : CuspidalWord.{u,v} E.canonicalTopologicalData n (a+a)),
    (∀ i j, (W.label i).rank = (W.label j).rank) → W.Paired σ hσ →
    letI := E.canonicalTopologicalData.topology
    ∀ (hc : Continuous σ) (ψ : UnitaryAdditiveCharacter E.Carrier),
    (∀ x, ψ (σ x) = ψ x) →
    let θ := glTwist σ n hσ
    let m := a+a-1
    let N := upperUnipotent n E.Carrier
    let χ := entrywiseCharacter ψ.complex n
    ∃ (hI : W.induced.HasFiniteLength) (S : W.induced ≃ₗ[ℂ] W.induced)
      (hs : ∀ g v, S (W.induced.representation g v) = W.induced.representation (θ g) (S v))
      (T : W.reverse.induced ≃ₗ[ℂ] W.reverse.induced),
      (∀ g v, T (W.reverse.induced.representation g v) =
        W.reverse.induced.representation (θ g) (T v)) ∧
      (∀ ℓ : functionals N χ W.induced.representation, ∀ v, ℓ.val (S v) = ℓ.val v) ∧
      (∀ ℓ : functionals N χ W.reverse.induced.representation, ∀ v, ℓ.val (T v) = ℓ.val v) ∧
      let Z := GLComplex.pinned.{w,u,v} E.canonicalTopologicalData σ hσ n hc W.induced hI S hs
      ∃ e : (Z.last m).val.representation.Equiv W.reverse.induced.representation,
        ∀ x, e (Z.projection m (Z.traceDiagram.op m x)) =
          ((-1 : ℂ)^m * (-1 : ℂ)^a) • T (e (Z.projection m x))

end Langlands.Endoscopy.TwistedAubert
