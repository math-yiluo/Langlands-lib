import Langlands.Representation.NormalizedIntertwining.Normalized

/-!
# Existence of rational presentations of the unnormalized intertwining operators

Waldspurger (2003), Théorème IV.1.1, for the operators `M(σ, π, s)` between normalized block
inductions of `GL_N` over a p-adic field (Mœglin–Waldspurger 1989, §I.1, p. 607): the
standard intertwining integral converges where `Re(s_i - s_j)` is large for
`(i, j) ∈ inv(σ)`, and its values there are those of a rational family in `q^{-s}` in the
compact picture. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- Every block induction of irreducible admissible representations has a presentation of
`M(σ, π, ·)` for the Haar measure on `F` self-dual for `ψ`. -/
def UnnormalizedPresentationExistence : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) →
    ∀ σ : Equiv.Perm (Fin B.length),
      ∃ P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
        IsSelfDualUnnormalizedPresentation F ψ ν σ π P

end Langlands.NormalizedIntertwining
