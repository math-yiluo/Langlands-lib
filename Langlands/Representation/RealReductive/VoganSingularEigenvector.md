# Simultaneous eigenvectors for singular rotations

For a fine compact label and a nonzero vector $x$ on its inducing character line, `exists_singularEigenvector` constructs a `SingularEigenvector`. Its nonzero vector $y$ is a simultaneous eigenvector for all the chosen positive singular rotations, with each eigenvalue squaring to $-1$. Whenever an element of the subgroup they generate acts by a scalar on $x$, it acts by the same scalar on $y$.

Each rotation $r$ has square acting by $-1$ on $x$ by the coroot sign formula and `singular_sign`. Starting from $x$, impose one eigenvector condition at a time over the finite set of positive singular roots. If the present vector $v$ already has eigenvalue $i$ for $r$, keep it. Otherwise use the nonzero vector $rv-iv$. Because $r^2v=-v$, the new eigenvalue is $-i$. Commutativity preserves every previously imposed eigenvector condition and every scalar relation from $x$, including the identities for the squares.

The accompanying `stabilizer_scalar` deduces scalar action on $x$ for each element stabilizing the inducing character from multiplicity one. These are internal consequences of the singular rotation and character-space lemmas for comparing two labels by their eigenvalues.
