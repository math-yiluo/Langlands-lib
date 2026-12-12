# Temperedness of normalized unitary parabolic induction

The theorem `unitaryInductionTempered` proves
`UnitaryInductionTemperedStatement` using the compact-picture
coefficient estimate of Knapp, *Representation Theory of Semisimple
Groups* (1986), Proposition 7.14, printed pp. 185–187, and the
temperedness implication in §VII.11, property (2), printed p. 198. The
Harish-Chandra spherical function \(\Xi\) provides the coefficient
bound. This route uses the Library's \(L^{2+\varepsilon}\)-to-\(\Xi\)
implication and its integrability theorem for \(\Xi\). The argument
works for unitary tempered inducing data, including reducible data.

## Compact-picture representatives

Let \(K\) be the ambient maximal compact and \(K_M\) the maximal
compact of the zero Levi \(M\). The continuous sections on \(K\) with the
prescribed right \(K_M\)-covariance form a closed subspace of the
continuous functions with values in the inducing Hilbert space.
The \(L^2\) realization embeds this space injectively in the induced
Hilbert space. Injectivity uses continuity and positivity of Haar measure
on nonempty open sets.

For a continuous scalar kernel on \(K\), average the left translates of
a section. The supremum norm of the average is bounded by the supremum
norm of the kernel times the \(L^2\) norm of the section, using Haar
invariance and the probability normalization. Thus the average on
smooth restrictions extends to a map from the whole induced Hilbert
space into continuous sections. Composing with an ambient translate
and the \(L^2\) embedding agrees with translating the Hilbert-space
average. The maps agree first on the dense smooth restrictions and
then by continuity. `compactOrbitReproduction` gives a continuous
kernel reproducing a \(K\)-finite vector from its finite-dimensional
orbit. At this application the Borel space on \(K\) is identified with
the one induced from the ambient Borel space. The resulting section
represents the vector and its compact-picture translates.

The span of the values of such a section is finite-dimensional, since
every value lies in the image of its compact translate span under
evaluation at the identity. Covariance puts the \(K_M\)-orbit of each value within
the same span. Choose orthonormal bases for the value spans of two
sections. The Levi spherical coefficient bounds for these basis
vectors, together with boundedness of the sections, give a single
bound for all pairs of values on the two sections.

## The spherical coefficient estimate

The full Levi is of inner type by `langlandsDecomposition`.
Its zero reductive group and \(M\) have the same image in the units of
the ambient algebra, so their Lie algebras identify. The complexification
of this identification respects brackets and intertwines the adjoint
actions, transferring inner type to \(M\). Moreover every continuous
real character of \(M\) extends to the full Levi by the retraction
`zeroLeviPart`. Its square is trivial on \(M\) by the definition of the
zero Levi subgroup, so the zero group of \(M\) is all of \(M\).
Spherical inversion symmetry and `IsTempered.isTemperedXi_of_symmetry`
now give the inducing coefficient bounds on all of \(M\).

To bound an induced coefficient at \(g\), factor each \(k^{-1}g\) in
the order \(m\exp(X)n l\) with \(l\in K\). The normalized covariance
formula introduces the scalar \(\exp(\nu(X)+\rho_P(X))\).
Its modulus is \(\exp(\rho_P(X))\) because \(\nu\) is imaginary. The
pointwise bound is therefore a constant times
\(\exp(\rho_P(X))\Xi_M(m)\). `parabolicSphericalInduction` identifies
this expression with the average of the ambient Iwasawa weight at
\(j k^{-1}g\) over \(j\in K_M\).
Fubini and inversion and translation invariance of probability Haar
measure on \(K\) reduce the integral over \(k\) to \(\Xi_G(g)\).

The theorem `ParabolicPair.isUnitary_normalizedInduction` gives
unitarity, which restricts to the ambient zero group. The coefficient
estimate on that group yields `IsTemperedXi`.
Finally `sphericalXiLp` and `IsTemperedXi.isTempered_of_sphericalXiLp`
give `IsTempered` with respect to the supplied Haar measure.
