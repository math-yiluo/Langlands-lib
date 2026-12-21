# Dimension drop away from the regular locus

`NonregularDimensionDropStatement` is the split geometric-disc form of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 3.7.1
(printed pp. 46–47). The base field is finite, the pinned group is in
good characteristic, and the disc has coefficients in an algebraic
closure. The parameter has regular semisimple generic fibre. The claim
is that the complement of the regular open has dimension strictly below
the dimension of the affine Springer fibre.

`complementDimension` uses the integral affine tests of
`IndSchemePresentation.dim_le_iff`. A monic family parametrized by
`Spec A` contributes `ringKrullDim A` when `A` is a domain and no pullback
to a nonempty affine scheme lands in the open. In particular the exclusion
applies to maps to fields. Conversely, a nonempty affine pullback into
the open would give such a field point by taking a residue field.
Thus the image of each contributing family misses the open. For an
integral source this is the condition of lying in the reduced closed
complement in the stage through which the family factors. The empty
supremum is bottom, so the strict inequality in dimension zero requires
the complement to be empty. The full dimension is taken on any
presentation of the Springer functor.
