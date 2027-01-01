# Projective resolution for the intermediate pair

Fix a theta-stable parabolic with Levi $L$ and write $B=K\cap L$. For any
$(\mathfrak g,B)$-module $X$ the construction `intermediateResolution` gives a
`TestResolution` of $X$ by projective modules. This is an internal application
of `VoganLeviAdjunction` to the comparison of standard summands in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Theorem 6.6.15,
printed pp. 420–421. It provides test objects for the intermediate pair through
which theta-stable parabolic coinduction factors.

Restrict $X$ to the compact pair for $B$, using the compact Levi Lie inclusion.
The tangent condition follows from geometricity of the Levi section, and
equivariance follows from compatibility of the inclusion with the adjoint
actions. Induce this restriction by the enveloping algebra construction of
`VoganLeviInduced`. The identity of the underlying $B$-module corresponds
by `LeviInduced.arrowEquiv` to a map back to $X$. It is surjective because
it takes each generator to the corresponding vector of $X$.

Repeat this construction on successive kernels. The differential is the
presentation of a kernel followed by its inclusion in the preceding term.
Its range is that kernel by surjectivity, and its kernel is the kernel of
the presentation by injectivity of the inclusion. This proves both exactness
conditions. Each term satisfies the lifting test in any target universe by
`LeviInduced.projective`.
