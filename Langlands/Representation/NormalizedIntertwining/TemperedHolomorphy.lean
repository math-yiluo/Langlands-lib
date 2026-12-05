import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.Tempered

/-!
# Holomorphy and nonvanishing of normalized intertwining operators for tempered blocks

Mœglin–Waldspurger (1989), §I.1 (2), p. 607: if every `π_i` is tempered and
`Re(s_i - s_j) ≥ 0` for all `(i, j) ∈ inv(σ)`, then `N(σ, π, ·)` is holomorphic at `s` and
`N(σ, π, s) ≠ 0`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.1 (2): for irreducible admissible tempered blocks and `Re(s_i - s_j) ≥ 0` on
`inv(σ)`, `N(σ, π, ·)` is holomorphic at `s` and its value there is nonzero. -/
def TemperedHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt F ψ ν σ π s ∧
          ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0

end Langlands.NormalizedIntertwining
