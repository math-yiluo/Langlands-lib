# An invariant form for the compact action

For a module $X$ of the Harish-Chandra pair of a real reductive group,
`compact_isUnitarizable` gives a positive definite Hermitian form on its
carrier invariant under the maximal compact subgroup $K$.

Take any injective complex linear map $j$ into an inner product space.
`compactPairForm` constructs the form

$$
(x,y)\longmapsto \int_K \langle j(kx),j(ky)\rangle\,dk.
$$

For each $x$ the span of its orbit is finite dimensional. Extend the coordinate
functionals of a basis of that span to the carrier using a linear retraction.
Continuity of the matrix coefficients gives continuity of $k\mapsto j(kx)$
by a finite sum. Compactness gives integrability. Integration preserves the
Hermitian identities, and right invariance of Haar measure gives invariance
under $K$. For $x\ne 0$ the squared norm integrand is positive at the identity,
so its integral is positive. A linear injection as above always exists by
sending a vector to its finitely supported coordinates in $\ell^2$ on a
chosen algebraic basis.

This internal construction supplies compact unitarity on modules such as
Levi submodules of nilradical homology. Its intended application is the
compact type estimate for the summand comparison in Vogan, *Representations
of Real Reductive Lie Groups* (1981), Theorem 6.6.15, printed pp. 420–421.
The assertion of invariance concerns only the compact group.
