# Finiteness of nilpotent orbits for even special orthogonal groups

`evenNilFinite` proves `EvenNilFiniteStatement`: for a nonarchimedean
local field \(F\) of characteristic zero, every \(m\) and every
\(d\in F^\times\), the nilpotent elements of `lieSpace m d` fall into
finitely many orbits of the determinant-one group
`Generic.evenPoints m d` under the adjoint action
`Generic.evenAdjoint m d`.

## The general finiteness criterion

The proof applies `Tempered.NilFrame.finite` from the module
`Langlands.Endoscopy.Tempered.SplitNilFiniteProof`. For an invertible
matrix \(Q\) with \(Q^t=Q\) or \(Q^t=-Q\), a family of nilpotent
matrices \(X\) with \(X^tQ+QX=0\) and a function \(f\) on the family,
it concludes that \(f\) takes finitely many values, provided that
\(f(x)=f(y)\) whenever some invertible \(g\) satisfies
\[
 g^tQg=Q,\qquad \det g=1,\qquad X_x\,g=g\,X_y .
\]
Its proof records, for each \(X\), the entries of \(P^tQP\) and
\(P^tQXP\) in a finite set of field elements together with \(\det P\),
where the basis \(P\) comes from a skew \(\mathfrak{sl}_2\)-triple
through `Generic.skewTriple` and `stringFrame`; the finite set uses the
finiteness of \(F^\times/F^{\times2}\). Equal records for \(X\) and
\(Y\) give \(g=PR^{-1}\) with the three properties above. In particular
the matrix it produces has determinant one.

## Application to the even orthogonal form

Take \(Q\) to be `gram m d`. `Generic.EvenLowerRank.gram_unit` gives
its invertibility and `Generic.EvenLowerRank.gram_symm` its symmetry
\(Q^t=Q\). The family is indexed by the subtype of nilpotent elements
of `lieSpace m d`, with \(X_z\) the underlying matrix of \(z\). The
nilpotency hypothesis is the subtype property, and \(X_z^tQ+QX_z=0\)
is the membership of \(z\) in `lieSpace m d`. The function \(f\) is
\(z\mapsto\) the `evenPoints m d`-orbit of \(z\), whose range is the
set in the statement.

For the invariance condition, let \(g\) satisfy \(g^tQg=Q\),
\(\det g=1\) and \(X_xg=gX_y\). The first two equations are exactly
the membership conditions of `Generic.evenPoints m d`, so \(g\) is an
element of the determinant-one group, not merely of the full isometry
group. Multiplying \(X_xg=gX_y\) on the right by \(g^{-1}\) gives
\(gX_yg^{-1}=X_x\), which is the action of \(g\) on \(y\) under
`Generic.evenAdjoint m d`. Hence `MulAction.orbit_eq_iff` identifies
the orbits of \(x\) and \(y\), and the set of nilpotent orbits is
finite.
