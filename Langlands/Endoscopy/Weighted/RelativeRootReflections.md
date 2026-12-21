# Reflections in the restricted roots of an invariant Levi cut

The real root sets used in the Levi sums of C. Halleck-Dubé, *The weighted
fundamental lemma for non-split groups*, arXiv:2611.26750v1, §§16–17,
can be obtained from a root datum with an invariant regular direction and
a Weyl-invariant metric. Here `LeviDirections` and `InvariantFrame` supply
these hypotheses. `InvariantCut.fixedRow` constructs the corresponding
`LeviRootRow` at every level of the rational Levi interval.

For an orthogonal set of absolute roots, induction multiplies their
reflections on the character lattice. Each new coroot annihilates the
previous roots, so the product subtracts the sum of the individual
corrections. The product lies in the absolute Weyl group and sends every
absolute root to a root.

Suppose a restricted root $r$ has no double. The absolute roots restricting
to $r$ are pairwise orthogonal by `RelativeRootFibers`. Let $c$ be their
coroot sum. On fixed real cocharacters the transpose of the product acts by
$x\mapsto x-\langle r,x\rangle c$. The proof checks the equality on the
integral character lattice and then extends to rational characters. The
metric hypothesis gives an isometry. Evaluation against other roots shows
that $s-\langle s,c\rangle r$ is a relative root and that the coefficient
is an integer.

For a general root $r$, choose a multiple $nr$ with no double and use $n$
times the coroot constructed for $nr$. This leaves the reflection unchanged,
gives pairing two with $r$, and preserves integrality. Thus
`GMFamily.isRootSet_of_reflections` applies even in the nonreduced case.
Finally the roots of an invariant cut restrict to exactly the roots that
vanish on a defining fixed vector. The result for each cut follows from
`GMFamily.isRootSet_leviRoots_posSet`.
