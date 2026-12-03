# The global transfer in the already split case

Suppose a global matrix chart identifies the finite-dimensional algebra `A`
over `F` with `Matrix (Fin (r + 1)) (Fin (r + 1)) F`. The chart gives an
isomorphism from the unit group scheme of `A` to `GL_{r+1}`.
`splitAlgebraTransfer` is the order isomorphism of subrepresentation
lattices induced by normalized transport of the canonical quotient `L²`
spaces along this group isomorphism. It sends a subrepresentation to its
image under the linear isometry, with the acting group changed through the
adelic point isomorphism.

A subrepresentation is closed exactly when its image is closed, because
the ambient isometry is a homeomorphism. The order isomorphism preserves
the zero subrepresentation and pulls back every closed invariant
subspace of the image. This proves that it takes closed irreducible
summands to closed irreducible summands. The restricted isometries also
transport an intertwining equivalence of two images back to the source
summands, as in `splitAlgebraTransfer_reflects_isometry`.

At each finite place, the affine point formula for `matrixChartIso`
identifies the local point isomorphism with `divisionSplitChart` for the
base-changed chart. The global point map commutes with the insertion of
this local factor into the adelic group, as seen on all place projections.
`splitAlgebraTransfer_constituents` pulls a source constituent back through
the inverse local isomorphism, which preserves irreducibility and
admissibility. Composing its embedding with the global isometry embeds
the transported constituent. Pullback along the original local isomorphism
recovers the source representation. Chart independence gives the
comparison through every matrix chart. The exceptional set is empty.

`divisionGlobalJacquetLanglands_degreeOne` gives the clauses of
`DivisionGlobalJacquetLanglandsStatement` for `r = 0`. In dimension one the
algebra map identifies `A` with `F`, and `F` with the algebra of `1 × 1`
matrices over `F`. Thus the split construction applies with the same
canonical quotient hypotheses. This is the degree-one case of the
unit-group transfer in Badulescu, *Global Jacquet–Langlands correspondence,
multiplicity one and classification of automorphic representations* (2008),
Theorem 5.1(a), with both the matrix rank over the division algebra and the
degree of the division algebra equal to one.
