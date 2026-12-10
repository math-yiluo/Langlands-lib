# The simple inverse on compact-finite scalar complex flat families

`IsKPComplexSimpleFlatValue` expresses the simple Gamma normalization
in the scalar principal series parameters. The continued value is
holomorphic for \(n\operatorname{Re}(s_i-s_j)>-1\) and satisfies the
cleared Gamma identity on the convergence half-plane.

`kpComplexAdjacentScalarInverse` chooses normalized singleton presentations
for the specified character blocks and their swap. Their regular loci
intersect in an open dense set after transport to the scalar exponents.
At a parameter in this set with \(|n\operatorname{Re}(s_i-s_j)|<1\),
the first continuation is compact-finite in the swapped principal series.
The opposite continuation through that value gives \(n^2\) times the input.

The proof uses flat-family uniqueness to express the scalar input and
the flat family through the intermediate value by `changeExponents`.
The shifts by the character exponents translate the continuation
hypotheses into those of `kpComplexAdjacentFlatInverse`.
