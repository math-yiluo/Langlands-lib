# A fixed axis and the pure hyperbolic plane

For an empty diagonal index type the form `extendedFramePair` has just the
two hyperbolic coordinates. `purePlaneFrame` embeds its isometries into
`frameUnitary` by adjoining a fixed first coordinate. The homomorphism is
injective and every element in its image fixes $(1,0,0)$. If the new line
coefficient $a$ is a unit, `exists_purePlaneFrame` shows that these are
all the isometries fixing this vector.

The proof rewrites a triple as an extended frame with empty block together
with one extra line. The pairing is then a sum. For an isometry fixing the
first basis vector, pairing against that vector and cancelling $a$ shows
that the extra coordinate is unchanged. Cancelling the line contribution
in the pairing identity leaves the hyperbolic pairing. Now
`exists_pairingIsometry_prod` and `extendedFramePair_separates` show that
the isometry acts by a plane isometry and the identity on the line.

For a finite free coefficient algebra over a topological ring,
`continuous_purePlaneFrame` follows by evaluating the isometry and its
inverse on triples. For a finite dimensional rational coefficient algebra
and symmetric rational line coefficient, `purePlaneFrame_extend` proves
compatibility with scalar extension by testing on a scalar-extended basis
and using `extendPlaneIsometry_tmul` and `extendFrameUnitary_extension`.
