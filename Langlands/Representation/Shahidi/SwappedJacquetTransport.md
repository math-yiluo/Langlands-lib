# The swapped Jacquet integrand as an original integrand after `swapRank`

The module `Shahidi/JacquetIntegral` defines two scalar Jacquet integrands on
`GL_(m+n)(F)`. The original integrand of type `(m, n)` integrates over the radical
attached to the Weyl representative of type `(m, n)`. The swapped integrand integrates
over the exchanged radical, attached to the representative of type `(n, m)` read on
`GL_(m+n)` through `swapRank`.

This module proves that the swapped integrand of a function `B` on `GL_(m+n)(F)` is the
original integrand, with the block sizes exchanged, of `B ∘ swapRank`, a function on
`GL_(n+m)(F)`.

## Results

- `swapRank_swapRank`: transporting the rank there and back is the identity.
- `swapRank_blockWeyl`: the Weyl representative of type `(N, M)`, read on `GL_(M+N)`, is
  the inverse of the representative of type `(M, N)`.
- `swapRank_intertwiningUnipotent`: the exchanged radical of type `(N, M)`, read on
  `GL_(M+N)`, is the original radical of type `(M, N)`.
- `upperJacquetKernel_eq_intertwiningJacquetKernel`: the conjugate characters of the two
  radicals, for blocks of sizes `m + 1` and `n + 1`, agree.
- `swappedJacquetIntegrand_eq_swapRank` and `hasSwappedJacquetIntegral_iff_swapRank`: the
  identity of integrands and, consequently, of stabilized integrals.

## Origin

Shahidi's local coefficient compares the Jacquet functional of `I(s, π₁ ⊗ π₂)` with that
of `I(-s, π₂ ⊗ π₁)` (Shahidi 1984, printed page 72). The second functional is the
original Jacquet functional of the exchanged pair. These lemmas transport between the two
descriptions by renaming coordinates.
