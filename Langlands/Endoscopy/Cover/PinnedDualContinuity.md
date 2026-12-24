# Continuity of the pinned dual torus embedding

`Langlands.Endoscopy.Cover.PinnedDualGroup.continuity` proves
`PinnedDualGroup.ContinuityStatement`. For a pinned dual group \(D\), the
dual torus with its evaluation topology maps continuously to
\(\mathrm{GL}_n(\mathbb C)\) by the matrix realization \(j\). This is the
continuity condition on \(j\) in `IsPinnedRealization`. The argument uses
only the algebraic representation of the complex group and its restriction
to the pinned torus.

## A constant diagonalizing matrix

`MatrixRepresentation.exists_hasTorusCharacterDiagonal` applies to the
restriction of \(D\)'s representation to its split maximal torus \(\widehat T\).
It gives a constant change of basis and one rational character per coordinate,
with a diagonal formula on affine points over every coefficient algebra.
`HasTorusCharacterDiagonal.rationalPoint` specializes that formula at the
ground field. It passes from rational matrices to affine matrices and
identifies the resulting units with rational character evaluations.

Now write \(e:X^*(\widehat T)\to Y\) for the weight map of the given duality,
where \(Y\) is the cocharacter lattice on the original side over the
splitting field. Apply the formula to `D.torusPoint t`, use the compatibility
of rational matrices with conjugation, and evaluate characters by
`D.characterValues_torusPoint`. The result in `exists_diagonal_torusEmbedding`
is a matrix \(Q\) and an indexed family of characters \(\chi_a\) such that
for every dual point \(t\),
\[
 Qj(t)Q^{-1}=\operatorname{diag}\bigl(t(e(\chi_a))\bigr)_a .
\]

## The evaluation topology

The coordinate map from `AnalyticDual` to the product of copies of
\(\mathbb C^\times\) is continuous by the definition of its topology.
Each coordinate above is therefore continuous as a complex-valued function.
Taking diagonal matrices proves continuity of the matrix values of the
conjugated homomorphism. Its inverse matrices are obtained by first inverting
the input, so their values are continuous as well. `Units.continuous_iff`
gives continuity into the general linear group. Multiplication on the left
by \(Q^{-1}\) and on the right by \(Q\) gives the desired continuity of \(j\).
