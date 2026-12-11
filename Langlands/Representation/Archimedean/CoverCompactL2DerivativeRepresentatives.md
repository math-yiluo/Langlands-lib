# Continuous representatives of compact \(L^2\) derivatives

`RealReductiveGroup.coverCompactL2DerivativeRepresentative` gives a continuous
linear operator for each compact Lie algebra word. Its domain is the product
of the Haar \(L^2\) word spaces, and its codomain is the supremum-norm space
of continuous functions on the covered compact group. On a left derivative
family it returns the unique continuous representative of the chosen word.

The operator is the finite sum of coordinate projections followed by the
bounded kernel operators of `exists_coverCompactL2Parametrix`. The
fundamental theorem of calculus for the regular \(L^2\) action gives an
integral identity between successive derivatives. Inclusion into \(L^2\)
commutes with these integrals and is injective on continuous functions, so the
same identity holds in the supremum norm. Differentiating this identity
recovers the left derivative family on continuous functions. Inversion and
the conversion between compact left and right derivatives give smoothness
along the compact one-parameter subgroups.
