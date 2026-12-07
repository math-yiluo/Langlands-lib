# Proof of the reduction of MW Proposition I.10 for Speh blocks

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.SpehBlockHolomorphyReductionProof`.
The theorem `spehBlockHolomorphyReductionStatement` proves
`SpehBlockHolomorphyReductionStatement` (module `Archimedean.SpehBlockHolomorphyReduction`):
Lemma I.8 (ii) for discrete series (`DiscreteSeriesSegmentDiagramStatement`) and the pointwise
identification of the normalized operator of segment quotients with the restricted operator
`N_σ` (`SegmentQuotientIntertwiningAtPointStatement`) imply MW Proposition I.10 for Speh blocks
over `ℝ` and `ℂ` (`SpehBlockHolomorphyStatement`). The proof follows Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.10, printed p. 639, in the case
`e(J_k) = 1`, where no reduction from a unitary block to its Speh factors is needed.

## Combinatorial lemmas

- `refinedPermutation_segmentPosition_lt`: the permutation `σ = refinedPermutation` of
  `segmentBlockShape n k`, refined uniformly into `k_i + 1` blocks of rank `n_i + 1`, keeps the
  order of the factors of each segment. Two factors `(i, c₁)`, `(i, c₂)` with `c₁ < c₂` of the
  same segment are not inverted, by `mem_refinedPermutationInversions_iff` (the inversions of a
  refined permutation lie over inversions of the coarse permutation, and `(i, i)` is none), and
  `σ` is injective.
- `re_le_of_sort`: after `Tuple.sort` of `j ↦ -Re(v_j)`, the real parts of `v` decrease.

## The case of the segment block shape

`spehBlock_segmentBlockShape` proves the conclusion for blocks `J` on `segmentBlockShape n c`
with `J_i` realizing `J(δ_i, -c_i/2, c_i/2)` and parameters with `Re(t_k - t_l) > -1` for
`k < l`, for a permutation `τ` of the blocks. It applies `DiscreteSeriesSegmentDiagramFor` with
the positions `x_i = -c_i/2`, so that `μ(t)_i = t_i + 0`, and

- `w'` the sorting permutation of the real parts of `λ(t)` in decreasing order, so that
  `λ'(t) = w'⁻¹ λ(t)` has decreasing real parts and condition (a) holds;
- `σ` the permutation moving whole segments by `τ`, which gives condition (b) by the first
  lemma;
- condition (c), which is the hypothesis on `t` since `μ(t) = t`.

The diagram gives the family `E`, the holomorphy of `A₃` and of `N_σ` at `t`, and that every
value of `N_σ` at `t` is nonzero. `SegmentQuotientIntertwiningAtPointFor`, applied to the same
data and the same `E`, gives the holomorphy of `N(τ, J, ·)` at `t`. For a value `A` of
`N(τ, J, ·)` at `t`, take values of `A₃` and of `N_σ` at `t` from presentations regular at `t`;
the identification gives `Aσ ∘ T₁ = T₂ ∘ A` with `T₁` bijective, so `A = 0` would give
`Aσ = 0`, contradicting the diagram.

## General block shapes

`spehBlockHolomorphyFor_of` reduces an arbitrary block shape `B` to this case. The hypothesis
gives, for every block `k`, a rank `d_k > 0`, an integer `c_k`, a discrete series `δ_k` of rank
`d_k` and `(c_k + 1) d_k = B.size k`. Writing `d_k = n_k + 1` and substituting the sizes of `B`
by `(c_k + 1)(n_k + 1)` turns `B` into `segmentBlockShape n c` up to the proof fields, which are
definitionally irrelevant, so the previous case applies. The theorem
`spehBlockHolomorphyReductionStatement` combines the cases `ℝ` and `ℂ`.

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
  §I.8 and §I.10, printed pp. 633–634 and 639 (`moeglin-waldspurger-1989-residual-spectrum`).
