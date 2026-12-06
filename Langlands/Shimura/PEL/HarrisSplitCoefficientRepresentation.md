# Matrix realization of the Harris algebraic coefficients

The complex splitting presents the Harris group as one general linear factor
for each real place and one multiplicative group for the similitude
multiplier. `harrisSplitGroup` indexes the factors by a finite ordinal so the
group scheme lies in the universe of \(\mathbb C\). The place equivalence
records how these factors match the Harris charts.

`harrisSplitCoefficientRepresentation` realizes an algebraic coefficient
\(\rho\) as a matrix representation of this group scheme. On the global
sections of a complex test scheme, the inverse splitting gives a similitude.
Scalar extension through \(L\) gives the point acting on the scalar-extended
coefficient space. The basis obtained by scalar extension from \(W\) gives
the matrix of this action. Naturality of the splitting, scalar extension,
and \(\rho\) shows that the matrices commute with pullback, so the
functor-of-points construction gives a group-scheme homomorphism.

`HarrisSplitCoefficientRepresentationStatement` asserts that this
representation is irreducible when the complex coefficient action is
irreducible. It also identifies the trace at each
`harrisSplitDiagonalRationalPoint` with `harrisSplitDiagonalCoefficientTrace`.
The proof uses the global-sections isomorphism for \(\operatorname{Spec}
\mathbb C\) to evaluate the matrices on complex points. The resulting points
surject onto the complex coefficient point group, and the basis equivalence
intertwines the two actions. Irreducibility on complex points implies
irreducibility on affine tests. For the trace comparison, the place
equivalence puts the diagonal entries back in the order of the Harris
charts, and the trace of the matrix equals the trace of the linear action.

`harrisSplitAffinePointCoordinates` expresses the split group coordinates
over an affine test algebra via the affine sections isomorphism.
`harrisSplitCoefficientRepresentation_affineMatrix_mulVec` identifies
matrix multiplication on that test with the coefficient action in
the basis extended to the same algebra. The point functor's coefficient
naturality transports the calculation from global sections.

This comparison gives a group-scheme realization of the finite-dimensional
coefficient trace used in the proof of Kottwitz's Lemma 3.1, printed page
659. [Kottwitz, *On the \(\ell\)-adic representations associated to some simple Shimura varieties*](https://doi.org/10.1007/BF02100620)
