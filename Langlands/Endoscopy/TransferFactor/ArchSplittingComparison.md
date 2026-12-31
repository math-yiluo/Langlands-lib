# Change of splittings in the archimedean factor

This is the splitting step of Langlands–Shelstad (1987), Theorem 3.7.A,
using §§2.1, 2.5–2.6, 3.1 and 3.5. The reductions parallel the pinned and
splitting comparisons for `WeilRelativeIndependence`.

The proof matches the two root data via the weight equivalence and
identifies the dual torus maps. Repinning gives pinned realizations.
The simple Tits results and braid relations then supply the representative
identities used to compare the $\chi$-data embeddings. Coherence gives
both the cocycle class comparison and uniqueness of its paired value.

For a change of splittings the argument reindexes roots, constructs
transports of the pinnings by conjugation, and compares the two
$\Delta_{III_2}$ cocycles. Their quotient is a coboundary and has trivial
pairing.

For a fixed admissible embedding $T_H\to T$, each auxiliary dual embedding
$\widehat T\to\widehat G$ sends $s_T$ to $s$. In
`sT_eq_of_isQuasiSplitChoice`, the two transports of a cocharacter differ
by an element of the coroot span on the $H$ side. The character determined
by $s$ is trivial on this span. Thus both proposed preimages map to $s$
under the first dual embedding, whose injectivity gives their equality.
This fixes the two terms involving $s_T$ and completes the comparison.
