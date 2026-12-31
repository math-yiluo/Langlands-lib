# Proof of stability by comparing reverse fibres

`stableKernel` proves [`StableKernelStatement`](StableKernel.md)
assuming `OrdinaryComparison` for `identityLieData K H` with the same
kernel \(Q\) on both sides. Fix a regular \(y\), rational representatives
\(Y\) of its stable class and stably conjugate regular \(w,v\).
Multiplication and
inversion of geometric conjugators give transitivity and symmetry
of the relation defining the stable class. Hence the reverse image
fibres at \(w\) and \(v\) coincide as sets.

Take the reverse representatives and their full stable class
presentations supplied by `OrdinaryComparison` at \(w\). Reuse their
points at \(v\), transporting the proof that they form a transversal
across the equality of the two fibres. In both comparisons use the
given \(Y\) for the forward fibre and for the stable class of \(y\).

All transfer factors in the sums are one on the respective image
relations. With \(Z\) the common reverse representatives and \(n_z\)
the number of rational classes in the stable class of \(z\), the two
identities for \(t=w,v\) become
\[
 \gamma_Q \sum_{a\in Y}\widehat i_Q(a,t)
 =
 \gamma_Q \sum_{a\in Y}\sum_{z\in Z}
     n_z^{-1}\widehat i_Q(a,z).
\]
The right sides agree term by term because the transported transversal
retains the points and their class presentations. Cancel the common Weil index on
the two left sides using `ComparisonReduction.gamma_ne` and
`LieKernel.weil`.

For an ordinary row with regular parameter \(y\), the sum on the left
before scaling is the target column in [`WeylRowsStatement`](WeylRows.md),
since each weight in `ordinaryTarget` is one.
