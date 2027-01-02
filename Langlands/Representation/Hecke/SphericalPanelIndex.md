# A panel index as a root group index

Let $I$ be the parahoric of a chamber and $J$ the parahoric of its reflection
through the wall of a simple affine root $\psi$. For any normalizer lift of
this reflection, the conjugate of $I$ is $J$. With $U=U_\psi$, the theorem
`panel_index` identifies $[I:I\cap J]$ with $[U:U_{\psi+}]$.

Indeed $U\subset I$ by positivity of $\psi$. Applying
`chamberSimpleFactorization` to inverses gives representatives in $U$ for the
cosets of $I\cap J$ in $I$. It remains to identify $J\cap U$. At each point
of the reflected chamber, a member of this intersection belongs to the
nonnegative root filtration by `rootGroupParahoricFiltration`. Thus it belongs
to the root fixer of the reflected chamber. This fixer is $U_{\psi+}$ by
`ChamberWallRootGroups`, since the chamber is on the negative side of the
wall and its closure meets the wall. Conversely the root fixer belongs to
$J$, and $U_{\psi+}\subset U$.
