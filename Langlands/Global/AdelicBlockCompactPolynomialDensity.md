# Density of polynomial angular tests

The standard compact subgroup of \(\mathrm{GL}_n(\mathbb A_F)\) is the
product of its archimedean and finite standard compact subgroups.
A polynomial angular test is the product of a real-coordinate
polynomial with complex values on the archimedean matrix coordinates
and a continuous function on the finite factor. The finite function
is right invariant under an open subgroup of the finite adelic
general linear group contained in the finite standard compact.
`CompactPolynomialTestDensityStatement` states that the complex
linear span of these products is dense in the uniform norm.

The proof uses the complex Stone–Weierstrass theorem in
`ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`.
Real-linear coordinates separate distinct archimedean matrices.
For distinct points of the finite factor, van Dantzig's theorem in
`finiteAdelicGL_nonarchimedeanGroup` provides an open subgroup
whose coset through one point excludes the other. The indicator
of that clopen coset is a continuous test at the chosen level.
The tests contain the constant function and are closed under
multiplication and conjugation. Products of finite factors are
invariant at the intersection of their levels. Thus the
star subalgebra they generate is their complex linear span.
