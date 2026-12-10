# Proof of the central character of normalized induction

`Langlands.RealReductive.basicCentralCharacter` proves
[`BasicCentralCharacterStatement`](BasicCentralCharacterStatement.md)
at its three universe parameters.

A central element commutes with the Lie algebra, so it lies in the Levi
centralizer. For a group of inner type, `zeroProjection` and
`splitProjection` decompose it as \(k a\) in \({}^{0}G A_G\). Since \(a\)
is central, so is \(k\), and `mem_maximalCompact_of_mem_center` puts
\(k\) in \(K\). The continuous real characters of the Levi take values
of square one on \(K\cap Z_G(A)\), so \(k\) belongs to the zero Levi
\(M\). Write \(a=\exp X\) with \(X\in\mathfrak a_G\). The definition of
a parabolic pair puts \(X\) in its split Lie algebra because it is fixed
by the involution and commutes with the Lie algebra. The Levi projections
`zeroLeviPart` and `splitCoord` recover the unique factors, and the zero
Levi factor belongs to \(Z(M)\) by centrality of \(z\) and \(a\).

On any nonzero vector in a restricted root space, the root equation
at \(X\) gives \(\alpha(X)Y=[X,Y]=0\). Thus every positive root and their
weighted half sum \(\rho_P\) vanish at \(X\). On smooth induced functions,
centrality gives \(F(z^{-1}x)=F(xz^{-1})\). Right covariance evaluates this
as the inducing operator at \(z\), with scalar
\(\omega_\delta(k)\exp(\nu(X))\). The multiplicative zero Levi projection
and additive split coordinate make this scalar a character with values
in \(\mathbb C^\times\). The smooth functions have dense image in the
Hilbert induction, so equality of the bounded operators there extends
to the whole space. For the subquotient assertion, lift each vector through
the given surjective intertwiner and use its linearity to pass the same
scalar through it.

The right covariance, the shift by the half sum of positive roots and the
left-translation convention are from Knapp, *Representation Theory of
Semisimple Groups* (1986), §VII.1, printed p. 168, around (7.2).
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, 2nd ed. (2000), §0.2.7, printed p. 4,
gives the scalar-action convention for central characters. The proof uses
the supplied inducing central character and the Library's split component
and Levi projections.
