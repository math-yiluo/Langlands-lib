# Conjugation in the central height domain

J. Arthur, *A stable trace formula I. General expansions*, §2, p. 26,
uses conjugation in $G_c(F_S)$ in the definition of $(G,S)$-equivalence.
For a central semisimple part $c$ the connected centralizer is $G$.
On the other hand, the orbital labels in `RationalOrbit` use conjugation
in the subgroup $G_S^Z$ on which the height lies in the image from $Z$.
`HeightConjugacyStatement` is a comparison for this passage to orbital
labels in (2.6), p. 29.

For a global component $i$ of a K-group over a number field, insertion
of tuples at $S$ has image exactly the adelic points equal to $1$ at
every place outside $S$. This assertion holds for any finite $S$.

Suppose now that $S$ contains all archimedean places. For every tuple
$g$ on the component indexed by $i$, there is a central tuple $c$ such
that $c^{-1}g$ has zero logarithmic height, written multiplicatively as
$1$. In particular, for any central torus $Z$ and any tuple of component
indices, each inner automorphism induced by a point on that tuple is
induced by a point in the height domain of $Z$. The correcting point
may belong to the full centre of the group even when the chosen $Z$ is
smaller. The statement makes no comparison of measures.
