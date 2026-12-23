import Langlands.Endoscopy.TwistedAubert.ColumnGeometry
import Langlands.Endoscopy.TwistedAubert.ColumnSocle

/-! # Twisted Weyl flags for ordered cuspidal inductions -/

namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear HarmonicAnalysis Whittaker
universe u v w

/-- The geometric comparison in the proof of AGIKMS Lemma 4.1.4.
Paired columns occur in opposite positions around the distinct fixed columns.
The twisting operator on the induction fixes a nonzero Whittaker functional. -/
def ColumnWeylStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {K : Type w} [Field K]
    [Algebra K E.Carrier] (c : E.Carrier ≃ₐ[K] E.Carrier) (hc : c * c = 1)
    {n r : ℕ} (_hn : 0 < n) (Y : GLComplex.{u,v} E.canonicalTopologicalData n)
    (L : Y.Columns) (P : PairSizes n r) (σ : Equiv.Perm (Fin L.shape.length))
    (pairs : ColumnOrbits L.shape σ P),
    letI := E.canonicalTopologicalData.topology
    ∀ (ψ : UnitaryAdditiveCharacter E.Carrier), Continuous c → (∀ x, ψ (c x) = ψ x) →
    Y.θ.toMulEquiv = glTwist c n hc →
    Y.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n) →
    (∀ i b, (pairs.index (.inl (i,b))).val =
      if b then L.shape.length - 1 - i.val else i.val) →
    Function.Injective (fun a => L.ρ (pairs.index (.inr a))) →
    (∀ i, ∃ h : (L.ρ (σ i)).rank = (L.ρ i).rank,
      let A : SupercuspidalRep.{u,max u v} (F := E.Carrier) (n := (L.ρ i).rank) :=
        h ▸ L.A (σ i)
      Nonempty (A.obj.representation.Equiv
        ((L.A i).obj.representation.comp (glTwist c (L.ρ i).rank hc).toMonoidHom))) →
    Nonempty (L.WeylData r)

end Langlands.Endoscopy.TwistedAubert
