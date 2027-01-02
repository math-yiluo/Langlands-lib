# Two covering maps on a common pin

`DescentInnerCoversStatement` expresses the change of coordinates needed
for the identity case of MW III.6.1 (1) and III.6.3. In the notation of
VII.5.2 (1), $G$ is the simply connected group for $\bar H$ and $B$ is the
one for $G'_\epsilon$. Assume the signed factors of `T : Triple G B` are
all one. This condition concerns their actual values before any rescaling.

`DescentInner.Identification T` specifies an isomorphism $a:G\to B$ over
$F$, with its map on the distinguished tori over $F$, an integral map on
geometric cocharacters inducing $j_*$, and the prescribed matching on
coroots. The two groups are quasi-split with rational chambers by `T`.
An arbitrary choice of geometric simple root vectors need not be rational.
The statement allows the vectors to be chosen afresh when identifying the
groups. The common presentation uses the first pin twice.

The mathematical reason for this reduction is that simple coroots form an
integral basis in the simply connected case. Unit factors make the
rational comparison an integral based isomorphism, equivariant by `T.galois`.
One can use rational simple root vectors in the chosen chambers for descent
of the pinned isomorphism. This argument also covers the empty basis.

For the second cover $Y$ of $E$, `a.Pulls Y Z` retains the map to $E$
as $Z=Y\circ a$, both on groups and on cocharacters. The index of $Z$
above $\tau(i)$ equals that of $Y$ above $i$. The conclusion requires $Z$
to be a based derived cover in its own right. In the square of VII.5.2 (1)
the right vertical map now absorbs $j_*$, so the horizontal map of the
triple $U$ on $G,G$ is the identity. The first cover $X$ is unchanged.
Each good set of places for $T$ remains good for $U$, using the first
unramifiedness and threshold bounds twice and the unit factors. No
hypothesis on unipotent comparison or on tests enters this statement.

This derived statement uses Mœglin–Waldspurger (2016),
`moeglin-waldspurger-2016-twisted-stabilization-1`, III.6.1 (1), p. 376,
and III.6.3, p. 383, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
and `moeglin-waldspurger-2016-twisted-stabilization-2`, VII.5.2 (1), p. 816,
and VII.5.9, pp. 830–831, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
