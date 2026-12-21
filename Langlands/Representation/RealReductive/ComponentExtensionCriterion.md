# A compact stabilizer test for a scalar extension

Write $M$ for the zero Levi of $P$, $H=G^\circ$, $D=M^\circ$ and
$V=M\cap U$ for a normal finite-index subgroup $U$ containing $H$.
The zero Levi of the component pair identifies with $M\cap H$, which
can be larger than $D$. `IsComponentConstituent` asks for an irreducible
representation there with an equivariant linear isometry into the
coefficient $\sigma$. For a discrete-series coefficient such a constituent
exists and can itself be taken in the unitary discrete series. Indeed,
`exists_discreteSeries_componentCoefficient` supplies a finite orthogonal
sum and the nonzero space of $\sigma$ forces its index set to be nonempty.

`HasComponentStabilizerBound` asks for a compact Cartan and a parameter
of a discrete-series subrepresentation on $D$, using the indicated slice
of a measure on the zero group of $M$. Every element of the maximal compact
of $M$ preserving this Cartan and parameter must belong to $U$.
This is a sufficient condition for `exists_disjoint_component_of_stabilizer`.
The inclusion of $M$ in $G$ sends $D$ into $H$ by continuity, so $D\le V$.
The vanishing theorem `intertwiner_eq_zero_of_fixesCartanParameter_mem`
then excludes intertwiners of this subrepresentation with its conjugates
by elements of $M$ outside $V$.

Suppose $U=H\cup Hm$ with $m$ in the compact Levi, $\sigma$ is irreducible
and unitary, and $m$ acts by a scalar $b$. Intersecting with $M$ gives the
corresponding factorization of $V$. The quotient $M/V$ embeds into $G/U$.
For any `IsComponentConstituent` $\tau$, the two embeddings on $D$ and
$M\cap H$ now meet the hypotheses of `exists_scalarModel_of_embeddings`.
Thus `isComponentExtensionInduction_of_stabilizer` realizes $\sigma$ by
finite-index induction from an extension of $\tau$ to $V$ on which $m$
acts by $b$. This derives the coefficient model in `ComponentExtensionInduction`
from parameter and scalar tests, including the case $m\in H$.
