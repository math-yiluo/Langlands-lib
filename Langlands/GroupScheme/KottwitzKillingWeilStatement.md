# Ambient Killing forms on corresponding norm-one groups

Let $E/k$ be a finite extension in characteristic zero, let $D$ be a central
division algebra over $E$ of degree $n$, and let $\Omega$ be an algebraically
closed overfield of $k$. Write $P$ and $Q$ for the Weil restrictions from $E$
to $k$ of the reduced-norm-one groups of $D$ and $M_n(E)$, respectively.

`Langlands.GroupScheme.KottwitzKillingWeilStatement` asserts the existence of
an isomorphism from $P$ to $Q$ over $\Omega$ with inner Galois discrepancies
on $P$. For every pair of affine group schemes $G,H$ locally of finite type
over $k$, suppose $i:Q\to G$ and $j:P\to H$ match under this isomorphism and
an ambient isomorphism from $H$ to $G$ over $\Omega$. If $di$ is injective,
then the diagonal Killing forms pulled back along $di$ and $dj$, in that order,
admit a `KottwitzHilbert.TraceDecomposition` of index $n-1$.

This internal statement combines geometric comparison of Weil restrictions
(`WeilNormOneComparisonStatement`) with the tangent formula in
`WeilNormOneLieStatement`. These connect a matching square of groups to the
compatibility of algebra and Lie algebra maps in `KottwitzKillingDivisionStatement`.
The degree-one case corresponds to zero tangent spaces.
