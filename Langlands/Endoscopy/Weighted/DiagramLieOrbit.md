# Which restricted orbit contains a centralizer root?

For the [orbit index](DiagramRootChart.md) of an ambient torus diagram,
`Represents i j` means that the centralizer root $j$ equals the
indivisible restriction at $i$ or twice that restriction. `Covers i j`
allows the restriction to be precomposed with a Galois action. A
representative gives a cover by taking the identity element.

Assume the sign description `HasDiagramCentralizerRoots` at $\epsilon$.
For each centralizer root $j$, `exists_cover` uses this description to
write $j$ as an ambient restriction. If the restriction has a half-root,
that half is indivisible. Indeed, a further halving would express $j$ as
four times an integral functional. Evaluating on its coroot would then
make $2$ divisible by $4$. This is `half_indivisible`. The orbit of the
resulting indivisible restriction supplies the cover in both cases.

Suppose precomposing any ambient restriction with the Galois action again
gives an ambient restriction. In `cover_unique`, two descriptions with
different multiplicities would give a half-root of an indivisible
representative after undoing one of the two Galois actions. For equal
multiplicities, cancellation over the integers exhibits equality in the
orbit quotient. Together these arguments give `existsUnique_cover`.

For the symmetric orbits in Kottwitz, *Transfer factors for Lie algebras*,
§§5.4 and 5.7, `symmetric_iff` shows that a Galois element taking the
representative restriction to its negative does the same for the
represented centralizer root, and conversely. Doubling cancels in this
criterion as well.
