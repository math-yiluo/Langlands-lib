import Langlands.Endoscopy.TwistedGL.PinnedPullback
import Langlands.Representation.NormalizedIntertwining.Normalized

/-! # The upper normalized operator for a twisted standard module -/

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear NormalizedIntertwining HarmonicAnalysis

universe u v z

/-- If all the inversions of the twisted permutation exchange blocks with
identical real exponents, the upper intertwiner is regular and bijective.
The last assertion allows any choice of the final inducing isomorphism. -/
def TopBijectionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {K : Type z} [Field K]
    [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier) (hc : c * c = 1)
    (hcont : letI := F.canonicalTopologicalData.topology; Continuous c)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (π : Blocks.{u, max u v} F.canonicalTopologicalData B)
    (s : Fin B.length → ℂ) (ρ : Equiv.Perm (Fin B.length)),
    letI := F.canonicalTopologicalData.topology
    let T := F.canonicalTopologicalData
    (∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
      T.IsTempered (π i).representation) →
    (∀ i j, i < j → ρ j < ρ i → (s i.rev).re = (s j.rev).re) →
    let δ := thetaBlocks F c hc hcont B π
    let t := thetaParameter s
    let D := permutedShape B.reverse ρ
    let δ' := permutedBlocks (B := B.reverse) ρ δ
    let t' := permutedParameter (B := B.reverse) ρ t
    (∀ i, Representation.IsIrreducible (δ i).representation ∧ (δ i).IsAdmissible ∧
      T.IsTempered (δ i).representation) ∧
    IsNormalizedHolomorphicAt.{u,v} F ψ ν (B := B.reverse) ρ δ t ∧
    ∀ R : InducedMap T B.reverse δ t δ' t',
      IsNormalizedValue.{u,v} F ψ ν (B := B.reverse) ρ δ t R →
      Function.Bijective R ∧
      ∀ (P : PinnedPullback F c hc hcont B π s)
        (E : Representation.Equiv (induced T D δ' t').representation
          (induced T B π s).representation),
        Function.Bijective (fun f => E.toLinearEquiv (R (P.equiv.toLinearEquiv f)))

end Langlands.Endoscopy.TwistedGL
