# Matrix coordinates at a split finite place

Let \(F\) be a number field, \(E/F\) a separable quadratic extension of
number fields, and \(B\) a central simple \(E\)-algebra of dimension \(d^2\)
with an \(F\)-linear involution \(\tau\) restricting to the conjugation of
\(E/F\).
The \(F\)-algebra action on \(B\) factors through \(E\).
At a finite place \(w\) write \(K=F_w\). When \(\Delta\) from
`UnitaryLocalQuadratic` is a square in \(K\) and \(w\) lies outside
`splitBadPlaces`, `exists_splitChart` gives a \(K\)-algebra isomorphism
\[
 M_d(K\otimes_F E)\ \simeq\ K\otimes_F B .
\]
It sends scalar matrices to the image of `centerMap` and intertwines
the adjoint for any supplied invertible Hermitian Gram matrix with
the base change of \(\tau\).

The completed tensor product comparison for \(E/F\) gives the maps
`centerCoordinate` to each completion \(E_q\) above \(w\).
`PlaceTensor.placeTensorEquiv` gives the corresponding maps
`algebraCoordinate` to \(E_q\otimes_E B\).
At least one center coordinate sends the split idempotent \(e\) to \(1\),
since \(e\) is an idempotent, its conjugate is \(1-e\), and these coordinates
jointly distinguish elements. Every product \(ez\) is a \(K\)-multiple of \(e\),
so the coordinate where \(e\) maps to \(1\) is a degree-one extension of \(K\).

`splitBadPlaces` is the image in \(F\) of the finite set of places of \(E\)
where \(B\) fails to split, supplied by Brauer finite support. Thus at the
selected \(q\), \(E_q\otimes_E B\) is a matrix algebra of size \(d\) by
dimension comparison. The induced maps from both sides to \(M_d(E_q)\)
are surjective. On each side, the image of \(e\) projects to \(1\) and the
involution exchanges it with its complement. Both sides have twice the
\(K\)-dimension of \(M_d(E_q)\), so `exists_exchange_equiv` gives the
isomorphism. The two projections agree on scalars and on their conjugates,
which proves compatibility with the entire completed center.

The construction implements the exchange-of-factors argument of Kneser,
*Lectures on Galois Cohomology of Classical Groups* (1969), §5.7,
printed p. 86 (PDF p. 92), using the Library's finite-place tensor
decomposition and Brauer finite-support theorem.
