# Coordinates on the underlying scheme of a torsor patch

Let $G$ be a group scheme over $S$, and fix $U\leftarrow K\rightarrow D$
over $S$. For a torsor $P$ under $G_U$, a `Chart X P` is a map $P\to X$
exhibiting $P$ as the pullback of the scheme $X$ to $U$. This construction
uses only the pullback property. It allows the action and torsor maps in
`FppfTorsor.Patch` to be evaluated before giving $X$ a global action.

For $a:T\to U$ over $S$, the equivalence `Chart.point` identifies points
of $P$ over $a$ with $X(T)$. The multiplicative equivalence
`ArrowDescent.groupPt` does the same for $G_U$ and $G$. Transport along
these equivalences defines `Chart.act` on $X(T)$. The lemmas `act_pre`,
`act_one`, `act_mul` and `simple` give naturality under further restriction,
the action laws and simple transitivity. For an actual pullback chart,
`canonical_act` recovers the original action by `pullbackPointsEquiv_smul`.
Similarly `Chart.send` transports a torsor arrow through two charts and
preserves the actions by equivariance.

`Chart.restrict` pastes the square for $P$ with its further pullback to $K$.
The extra group comparison in `reindex` disappears upon projecting to $G$,
which proves `project_act`. Projection also commutes with reindexed arrows.
Thus acting and transporting maps through the restricted charts agree with
using the original charts at the composite test arrows.

A `Model X A` consists of two such charts for a patch $A$, compatible with
its specified transition. The identity `restrictPatch_e_fst` gives this
compatibility for an actual restriction. For an arbitrary model,
`Model.act_eq` uses equivariance of the transition to identify the two
actions over every test factoring through $K$. For an arrow of patches,
`Model.send_eq` uses its commutative square to identify the two transported
maps on those tests.
