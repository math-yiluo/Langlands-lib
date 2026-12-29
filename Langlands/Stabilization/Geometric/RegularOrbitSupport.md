# Measured regular arguments at all places

Arthur, *A stable trace formula III*, §3, pp. 39–41, uses products of
local orbital functions on the Levi with central character. For
unitary central data, a choice of compact groups at infinity and Haar
frames, `regularPlaces` constructs the local measured arguments at
every place. `regularPlaces_cover` supplies `CoversRegular` and
`regularIndexEquiv` identifies the indices with the strongly regular
points of the components. The argument of each index is the point
specified by this equivalence.

The support issue at infinity is that a local Hecke test has compact
support modulo the central torus. Fix a strongly regular point \(x\)
and a compact set \(K\) whose central translates cover that support.
If \(zy\) is conjugate to \(x\), with \(z\) central and \(y\in K\),
then \(z^{-1}x\) is conjugate to \(y\) and belongs to the torus
centralizing \(x\). In a closed matrix representation this torus is
commutative with geometrically semisimple image. `compact_classes`
therefore puts \(z^{-1}x\) in a compact set \(B\), and all such
\(z\) belong to the compact image of \(B\) under \(b\mapsto xb^{-1}\).
The closed embedding of the centralizer quotient now gives compact
support on that quotient.

`smooth_arch_continuous` proves continuity from the local expressions
in matrix entries. Thus `measuredArch` obtains integrability on the
quotient for any chosen quotient measure. At finite places the
construction uses `measuredFinite`. The existence theorem
`regular_measure` supplies measures for both constructions.
Compatibility with the normalization of a prescribed stable basis
is a separate issue.
