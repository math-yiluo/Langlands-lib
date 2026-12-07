import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.Parabolic.FlattenedProductInduction

/-!
# Holomorphy of normalized intertwining operators of block-diagonal permutations

Induction in stages for the normalized operators `N(σ, π, s)` of Mœglin–Waldspurger (1989),
§I.1, p. 607. Group the blocks of a datum into consecutive groups, and let a permutation keep
every group in place and permute the blocks inside each group. If the normalized operator of
every group is holomorphic at its part of the parameter, the normalized operator of the whole
datum is holomorphic at the parameter. MW use this compatibility without comment, for instance
in §I.6.3, p. 622, where the operator between two products is a product of rank-one operators
`N(σ, δ[j] ⊗ δ'[j'], s)` inside a datum of many blocks. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

universe uF uV

/-- Holomorphy of the normalized operators of block-diagonal permutations. Let `B` be a block
shape, `S g` a block shape of the block `g` of `B`, `δ g` irreducible admissible blocks of
`S g`, `σ g` a permutation of the blocks of `S g` and `u g` a parameter of `S g`. Flatten the
blocks into the consecutive list `δ 0, δ 1, …` (`Parabolic.flattenedSmoothFamily`), let the
block-diagonal permutation send the inner block `j` of `g` to the inner block `σ g j` of `g`,
and let the flattened parameter take the value `u g j` at the inner block `j` of `g`. If
`N(σ g, δ g, ·)` is holomorphic at `u g` for every `g`, then the normalized operator of the
block-diagonal permutation on the flattened blocks is holomorphic at the flattened
parameter. -/
def BlockDiagonalHolomorphyStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{uF} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
    (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g)),
    (∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible) →
    ∀ (σ : ∀ g, Equiv.Perm (Fin (S g).length)) (u : ∀ g, Fin (S g).length → ℂ),
      (∀ g, IsNormalizedHolomorphicAt F ψ ν (σ g) (δ g) (u g)) →
      IsNormalizedHolomorphicAt F ψ ν
        ((B.flattenBlockEquiv S).symm.trans
          ((Equiv.sigmaCongrRight σ).trans (B.flattenBlockEquiv S)))
        (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
        (fun k => u ((B.flattenBlockEquiv S).symm k).1 ((B.flattenBlockEquiv S).symm k).2)

end Langlands.NormalizedIntertwining
