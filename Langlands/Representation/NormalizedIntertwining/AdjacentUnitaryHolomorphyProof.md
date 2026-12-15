# Holomorphy for an adjacent block exchange on the unitary axis

`adjacentUnitaryHolomorphy` proves
`Langlands.NormalizedIntertwining.AdjacentUnitaryHolomorphyStatement`. The
statement is the adjacent case of the first assertion of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989),
§I.1 (3). For irreducible admissible unitarizable blocks, the normalized
operator exchanging two adjacent blocks is holomorphic wherever their
parameters have equal real parts.

The lemma `adjacentInverse_of_cocycle` takes both permutations in the
normalized cocycle identity to be the same swap. The third presentation
in `NormalizedAdjacentInverseStatement` is indexed by the product of those
two swaps, so the cleared composition identity applies directly. This step
works for any swap.

The proof uses `normalizedCocycle` from `CocycleProof` in this lemma and
supplies the resulting inverse identity together with `adjoint` from
`AdjointProof` to `adjacentUnitaryHolomorphy_of_adjoint_inverse`. In that
reduction the two identities bound every scalar test of the forward cleared
numerator on a dense common regular locus of the unit circle in the difference of the exchanged
coordinates. The bound cancels the unit-circle zeros of the slice denominator.
Pulling back along that difference gives a presentation that is regular
wherever the two exchanged coordinates have equal real parts. See
`AdjacentUnitaryHolomorphyReduction` for the details.
