# Testing a finite combination of orbital rows

For a finite family of orbital rows $R_i$ with scalar coefficients $a_i$,
write $D(\varphi)=\sum_i a_iR_i(\varphi)$. Each row includes its own
term weights and each orbital integral uses its own compatible measure.
`RowChecks` asks, for each term representative $x$, for a compact clopen
neighborhood $U$ of $x$ disjoint from every orbit of the family that does
not contain $x$, with $D(1_U)=0$.

`RowChecksStatement` asserts that these finitely many checks imply $D=0$ on
all test functions for a continuous action of a locally compact second
countable group with two-sided Haar measure on a totally disconnected
locally compact Hausdorff space. If the orbits in the rows are closed, one
can choose such separating sets inside any prescribed neighborhoods, and
the checks are equivalent to $D=0$.

This criterion is derived from proportionality of compatible orbital
integrals along a single orbit. The indicator detects their common scalar
coefficient because the integral through $x$ is nonzero. For closed orbits
the complement of the finite union of the other orbits supplies an open
neighborhood of $x$. The criterion permits repeated orbits with different
choices of stabilizer Haar measure.
