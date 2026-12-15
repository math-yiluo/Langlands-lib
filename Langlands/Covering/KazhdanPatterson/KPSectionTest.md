# Restriction of covering tests near a conjugacy class

Let $R$ be a Hausdorff topological ring with open unit embedding and let a
central cover of $R^\times$ have the topology given by a local splitting.
Suppose an equivariant continuous section is defined on a conjugation-invariant
clopen subset of $R$. For a covering test and any lift $y$ over that domain,
`KPInvariantSection.exists_test` produces one Schwartz–Bruhat test on $R$.
On a neighborhood of $y$ it recovers the covering test from the projected
point, simultaneously for every conjugate by a covering element.

This follows from elementary properties of sections. `translate` multiplies
the section by a constant in the kernel, preserving equivariance by centrality.
Choose that constant so the section passes through $y$. Its image is open
because the projection is a local homeomorphism and the composite into $R$
is an open embedding. The restriction `test` is locally constant by continuity.
Its support on the domain lies over the compact projection of the original
topological support, intersected with the closed domain. Extension by zero
then gives the algebra test. Equivariance evaluates it on every conjugate.
