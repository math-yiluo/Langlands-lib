import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Unitary.Basic

/-!
# Holomorphy of normalized intertwining operators of adjacent transpositions on the unitary axis

Mœglin–Waldspurger (1989), §I.1 (3), first assertion, for the transposition `σ` of two
adjacent blocks (MW cite Shahidi 1983, Theorem 3.1; Shahidi 1984, Theorem 5.1; Arthur 1989,
Theorem 2.1): if every `π_i` is unitary and `Re(s_k - s_{k+1}) = 0`, then `N(σ, π, ·)` is
holomorphic at `s`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- MW §I.1 (3), holomorphy, for an adjacent transposition: for irreducible admissible
unitarizable blocks, adjacent indices `i`, `j = i + 1` and `Re(s_i - s_j) = 0`, the normalized
operator `N((i j), π, ·)` is holomorphic at `s`. -/
def AdjacentUnitaryHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (N : ℕ) (B : BlockShape N) (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B),
    (∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible ∧
        IsUnitarizable (π i).representation) →
    ∀ (i j : Fin B.length), j.val = i.val + 1 →
    ∀ s : Fin B.length → ℂ, (s i - s j).re = 0 →
      IsNormalizedHolomorphicAt F ψ ν (Equiv.swap i j) π s

end Langlands.NormalizedIntertwining
