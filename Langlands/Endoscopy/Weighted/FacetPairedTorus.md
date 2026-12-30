# Matching torus points through the tame graded field

`MatchedUnit` packages the scalar condition in `Chart.PairedTransporters`.
The two nonzero scalars lie in the tame fields and have the same graded term.
`Chart.MatchedTorus` imposes this condition on the values of all characters in
the common lattice. These definitions let one manipulate the torus factors
in a pair of normalizer words.

The proof of multiplicativity takes the reductions at the exact valuations,
where they are nonzero. The product has nonzero reduction at the sum of the
depths by multiplicativity of the graded reductions. Conversely, multiplying
an element by its inverse reduces to one at depth zero, so the reduction of
the inverse at the opposite depth is the inverse of the first reduction.
These operations give all integer powers. Character evaluation respects
multiplication and inversion, which gives the corresponding torus assertions.

For Galois equivariance, restrict both automorphisms to the tame fields.
They preserve valuations and act by the same operator on each graded piece.
For an integral scalar the valuation is nonnegative, hence so is the valuation
of its partner. At depth zero the uniformizer power used to define reduction
is one. The common graded reduction there is therefore an ordinary residue
for both scalars, even if their valuation is strictly positive.
