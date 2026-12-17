import Langlands.Endoscopy.TwistedGL.PinnedPullback
import Langlands.Endoscopy.TwistedGL.OrderedBlocks
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalTransport
import Langlands.Representation.NormalizedIntertwining.Normalized

/-! # Normalized values on pinned pullbacks -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis

universe u v z

/-- A normalized value with an explicitly named target. Only transport by
equalities of the shape, the representation data and the parameter is allowed. -/
def IsNormalizedTo {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} {B D : BlockShape n} (σ : Equiv.Perm (Fin B.length))
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {s : Fin B.length → ℂ}
    {τ : Blocks.{u,max u v} F.canonicalTopologicalData D} {t : Fin D.length → ℂ}
    (A : InducedMap F.canonicalTopologicalData B π s τ t) : Prop :=
  letI := F.canonicalTopologicalData.topology
  ∃ (h : permutedShape B σ = D) (hπ : HEq (permutedBlocks σ π) τ)
    (hs : HEq (permutedParameter (B := B) σ s) t), ∃ R,
    IsNormalizedValue.{u,v} F ψ ν (B := B) σ π s R ∧
    A = (inducedCast F.canonicalTopologicalData h hπ hs).toIntertwiningMap.comp R

/-- Invariant additive character normalization commutes with pinned pullback
on every value of the normalized operator for tempered blocks. -/
def PinnedValueStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} {B D : BlockShape n} (σ : Equiv.Perm (Fin B.length))
    {π : Blocks.{u,max u v} F.canonicalTopologicalData B} {s : Fin B.length → ℂ}
    {τ : Blocks.{u,max u v} F.canonicalTopologicalData D} {t : Fin D.length → ℂ}
    (A : InducedMap F.canonicalTopologicalData B π s τ t),
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    (∀ x, ψ (c x) = ψ x) →
    (∀ i, (π i).representation.IsIrreducible ∧ (π i).IsAdmissible ∧
      T.IsTempered (π i).representation) →
    IsNormalizedTo.{u,v} F ψ ν σ A →
    ∃ Aθ : InducedMap T B.reverse (thetaBlocks F c hc hcont B π) (thetaParameter s)
        (thetaBlocks F c hc hcont D τ) (thetaParameter t),
      IsNormalizedTo.{u,v} F ψ ν (B := B.reverse) (thetaWeyl σ) Aθ ∧
      ∀ (P : PinnedPullback F c hc hcont B π s) (Q : PinnedPullback F c hc hcont D τ t)
        (f : induced T B π s),
        Aθ (P.equiv.toLinearEquiv f) = Q.equiv.toLinearEquiv (A f)

end Langlands.Endoscopy.TwistedGL
