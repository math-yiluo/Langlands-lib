# Finite matrix data and determinant-one isometries

`splitNilFinite` proves `SplitNilFiniteStatement` from
`Tempered.NilFrame.finite`. That theorem works with an arbitrary
invertible matrix \(Q\) with \(Q^t=Q\) or \(Q^t=-Q\) over a
nonarchimedean local field \(F\) of characteristic zero. It applies to
any family of nilpotent matrices \(X\) with \(X^tQ+QX=0\) and to any
function on the family that takes equal values at \(X\) and \(Y\)
whenever \(Xg=gY\) for some \(g\) with \(g^tQg=Q\) and \(\det g=1\):
such a function has finite range. The module keeps the two steps
`Tempered.NilFrame.entries` and `Tempered.NilFrame.finite_of_code` as
separate public lemmas beside `Tempered.NilFrame.finite`.

The route is the usual one for finiteness of nilpotent orbits over a
field with finitely many square classes: complete the nilpotent element
to an \(\mathfrak{sl}_2\) triple, split the space into orthogonal
strings, and normalize the form on each string up to squares.

First `entries` uses `GaloisCohomology.Local.finite_quotient_range_powMonoidHom`
for the square map on \(F^\times\). Take representatives of the finitely
many square classes, add zero and one, and close the set under negation.
This gives a finite set \(A\ni 0,1\), closed under negation, such that
for each nonzero \(x\) some \(t\ne0\) has \(t(tx)\in A\).

For each \(X\), `Generic.skewTriple` in the matrix algebra supplies
\(h,f\), skew for \(Q\), with \(f\) nilpotent and
\([X,f]=h\), \([h,X]=2X\), \([h,f]=-2f\). The anti-involution is
transpose, and the trace pairing is nondegenerate. Passing to
endomorphisms of the column space, apply `stringFrame` to the form
\(B(v,w)=v^tQw\). Writing \(P\) for the matrix of the resulting basis in
the standard coordinates, the two matrices
\[
 P^t Q P,\qquad P^t Q X P
\]
have entries in \(A\). Record also \(\det P\). The first matrix
determines \((\det P)^2\) because \(\det Q\ne0\), so only finitely many
values of \(\det P\) occur.

Suppose \(X,Y\) give identical data via \(P,R\), respectively. Then
\(g=PR^{-1}\) has determinant one and satisfies
\[
 g^t Q g=Q,\qquad g^t Q X g=QY.
\]
Cancel \(g^t Q\) to obtain \(Xg=gY\). Thus each value of the recorded
data determines one value of the invariant. `finite_of_code` is this
last step in general: if \(c\colon\alpha\to D\) has finite target and
\(c(x)=c(y)\) implies \(f(x)=f(y)\), then \(f\) has finite range.

For the split matrices, `gram_swap` gives the requisite transpose
symmetry and `gramUnit` gives invertibility. The matrix \(g\) belongs
to `points` in both families, including the special orthogonal
determinant condition. Taking the invariant to be the adjoint orbit of
the nilpotent element proves the assertion.
