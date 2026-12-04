# Weyl cosets of the equal-block Levi

Let `F` be a nonarchimedean local field, `r > 0`, and let `σ` be a central
two-cocycle on `GL_{2r}(F)` with values in the `n`-th roots of unity, where
`n` is invertible in `F`. Write `L̃` for the full preimage in the cover of the
block-diagonal Levi `GL_r × GL_r` (`leviPreimage (twoBlocks r r hr hr) σ`).

`kpPermutationLift_mem_levi_or_signedWeyl_coset` states: if `g` is an element
of the cover whose projection is a permutation matrix, and `g` normalizes
`L̃` in the sense that `x ∈ L̃ ↔ g⁻¹ x g ∈ L̃` for all `x`, then either
`g ∈ L̃` or `w̃⁻¹ g ∈ L̃`, where `w̃ = kpSignedBlockWeyl σ hn hr` is the lift of
the signed block swap.

## Proof

Conjugating a transvection by a permutation matrix permutes its two indices.
The transvection with parameter one lies in the Levi exactly when both
indices lie in the same block. Thus a normalizing permutation sends each
block to a block. Its induced map on the two block indices is surjective,
so it either fixes both blocks or interchanges them.

A block-preserving permutation matrix is in the Levi by its entry formula.
In the other case, multiplying by the inverse of the block swap gives a
block-preserving permutation. The signed swap differs from the permutation
swap by a block-scalar sign, so it represents the same Levi coset. The
covered Levi is a full preimage, so membership in `L̃` is membership of the
projection in the Levi. This proves that the permutation lift belongs to one
of the two stated covered Levi cosets.
