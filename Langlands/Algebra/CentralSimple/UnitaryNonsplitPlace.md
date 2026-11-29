# Matrix coordinates at a nonsplit finite place

Let \(E/F\) be a separable quadratic extension of number fields and \(B\)
a central simple \(E\)-algebra of dimension \(d^2\) with an \(F\)-linear
involution \(\tau\) restricting to conjugation on \(E\). At a finite place
\(w\) of \(F\), put \(K=F_w\). When the image of \(\Delta\) from
`UnitaryLocalQuadratic` is nonsquare in \(K\), \(K\otimes_F E\) is a field.
The completed tensor decomposition then has exactly one place \(q\) above \(w\),
since the coordinate idempotents for two distinct places would give a
nontrivial idempotent in this field. Projection gives isomorphisms
`centerEquiv` to \(L=E_q\) and `algebraEquiv` to \(L\otimes_E B\).
The transported conjugation on \(L\) is nontrivial by its restriction to \(E\).

`ChartNormCondition` says that for every \(L\)-algebra matrix
identification of \(L\otimes_E B\) in which the transported involution is
adjoint to an invertible Hermitian matrix \(H\), the signed determinant
\((-1)^{\lfloor d/2\rfloor}\det H\) is a norm from \(L\).
`exists_nonsplitChart` takes an invertible Hermitian matrix \(G\) over
\(K\otimes_F E\). In even degree it requires `ChartNormCondition` for
the ambient involution and the signed determinant norm condition for \(G\).
It gives a \(K\)-algebra isomorphism \(M_d(K\otimes_F E)\simeq K\otimes_F B\)
that intertwines the adjoints and takes scalars to the image of `centerMap`.

The proof uses `localUnitaryDivisionCommutative` and
`unitaryDivisionSplitting` over the actual local extension \(L/K\) to
identify \(L\otimes_E B\) with a matrix algebra. The dimension gives
its size \(d\). `exists_hermitianGram_of_matrixInvolution` expresses the
transported \(\tau\) as the adjoint for a Gram matrix \(H\).
The center isomorphism transports \(G\), its adjoint and its determinant
condition entrywise. `UnitaryLocalWitt.exists_basisChange_adjoint` then
intertwines the two adjoints by matrix conjugation, which fixes scalar
matrices. Composing with the completion isomorphisms gives the result.

This implements the local splitting and Hermitian comparison in
Kneser, *Lectures on Galois Cohomology of Classical Groups* (1969),
§5.7, printed pp. 86–87 (PDF pp. 92–93).
