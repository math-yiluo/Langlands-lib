import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Classification.Tempered

/-!
# Holomorphy and nonvanishing of normalized intertwining operators in the convergent tempered range

For irreducible admissible tempered blocks and `Re(s_i - s_j) > 0` for all `(i, j) ∈ inv(σ)`,
`N(σ, π, ·)` is holomorphic at `s` and `N(σ, π, s) ≠ 0`: the standard integral converges
there (Waldspurger 2003, Proposition IV.2.1) and the Rankin–Selberg factors of tempered pairs
have no pole in `Re > 0` (Jacquet–Piatetski-Shapiro–Shalika 1983, §8). This is the strict
case of Mœglin–Waldspurger (1989), §I.1 (2), with the hypothesis on `inv(σ)` only; MW take the
strict case for all pairs `i < j` from Borel–Wallach. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- For irreducible admissible tempered blocks and `Re(s_i - s_j) > 0` on `inv(σ)`,
`N(σ, π, ·)` is holomorphic at `s` and its value there is nonzero. -/
def TemperedStrictHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        F.canonicalTopologicalData.IsTempered (π i).representation) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt F ψ ν σ π s ∧
          ∀ A, IsNormalizedValue F ψ ν σ π s A → A ≠ 0

end Langlands.NormalizedIntertwining
