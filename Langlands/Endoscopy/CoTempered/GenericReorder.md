# Generic equivalence for the reordering step

AGIKMS, proof of Lemma 6.4.3(1), uses equality of the Jordan–Hölder factors of the two inductions for the image calculation in Theorem 6.5.1. This module supplies a generic equivalence useful for a specialization argument toward that equality. The determinant argument below is an internal derivation.

`Mixed.UpperSeries.Presentations.genericReorder` assumes first countability of the group and one point where the rational presentation of the reordering arrow has nonzero denominator and the arrow is bijective. Every neighborhood of the marked exponent in the **full** parameter space then contains a point where the two induced representations are equivalent. This leaves finite length and the specialization of composition factors to separate arguments. It makes no claim that the arrow is bijective at the mark.

## Determinants on fixed spaces

`Mixed.Cleared.dense_bijective` transports the maps to compact coordinates based at the origin. Composing on the right with the inverse of the transported witness makes the maps endomorphisms of the target space, equal to the identity at the witness. They preserve the vectors fixed by any open subgroup contained in the chart subgroup. First countability and the nonarchimedean hypothesis yield a countable collection of these fixed spaces covering the target by smoothness. Admissibility makes each space finite dimensional.

Extend basis coordinates on each space to linear functionals on the ambient target. Clearing the denominator entry by entry gives an entire matrix whose determinant at regular points is the restricted determinant multiplied by the denominator to the dimension of the space. It is nonzero at the witness. By the identity theorem the nonvanishing locus of its product with the denominator is open and dense. Baire's theorem gives a dense intersection over all the fixed spaces. At each such point the map has zero kernel and every vector has a preimage, as both assertions can be checked in a fixed space containing the vector. Undoing the coordinate equivalences gives bijectivity of the original intertwiner.

## A witness on the imaginary locus

`WeylValue.RoundTrip` records a nonzero translation scalar and the two inverse identities for the same-Levi operators between the original and pullback parabolics. They imply bijectivity of the Weyl operator since translation and the changes of coordinates are equivalences. `genericReorder_of_imaginary` assumes this presentation of the arrow on imaginary parameters away from its denominator and an additional entire exceptional factor nonzero somewhere. If the reordering denominator vanished at every such imaginary parameter outside the exceptional factor, `Mixed.eq_zero_of_imaginary` would force it to vanish at the mark. Thus a regular witness exists. The same-Levi identities are explicit inputs here.
