import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Unitary.Basic

/-!
# Normalized intertwining operators on the unitary axis

Mœglin–Waldspurger (1989), §I.1 (3), p. 607: if every `π_i` is unitarizable and
`Re(s_i - s_j) = 0` for all `(i, j) ∈ inv(σ)`, then `N(σ, π, ·)` is holomorphic at `s` and
`N(σ, π, s)` is an isomorphism. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.1 (3): for irreducible admissible unitarizable blocks and `Re(s_i - s_j) = 0` on
`inv(σ)`, `N(σ, π, ·)` is holomorphic at `s` and its value there is bijective. -/
def UnitaryIsomorphismStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        IsNormalizedHolomorphicAt F ψ ν σ π s ∧
          ∀ A, IsNormalizedValue F ψ ν σ π s A → Function.Bijective A

end Langlands.NormalizedIntertwining
