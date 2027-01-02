# Transporting the second cover in fixed local coordinates

Let $T$ be a triple on $G,B$ and let `a : DescentInner.Identification T`
realize its rational cocharacter map by an isomorphism $a:G\to B$ over
$F$. Fix a measured `R : SelfComparison U V` on an identity triple $U$ on $G,G$.
`DescentInnerTransportStatement` gives a presentation on the original
triple in the coordinates of this common chart and the transport of its
tests to any selection realizing the chart at $U,V$.

## The maps and measures

`a.ordinary R` retains the system, occurrence, outside levels and
identity coefficient of `R.U`. The map from $B$ to the group of the
ordinary system goes through $a^{-1}$. In `a.chart R` the map from the
local group to $B_{F_v}$ goes through the original chart followed by
$a_{F_v}$. The two changes cancel in ordinary coordinates. In particular
the realization of tests, the compact reference sets and the exponential
graph are unchanged. The data `R.D` in `a.raw R s` are literally the
same, including both families of Haar measures and all the local
orbital data. Thus the measure on the second group is read in the
transported coordinates. No independent renormalization is made.

`a.Specializes R` is the remaining compatibility with $T$ at every
place. It is a conclusion of the statement. The intended construction
composes the second torus extension with the inverse of the torus
isomorphism of $a$, after scalar extension. Its index map on the roots
of $B$ goes first through $T.\tau$. The coroot formula for $a$ gives
compatibility on coroots, and its rational formula gives the localization
square with the original $j_*$.

## The pair of tests

`a.transport R s` keeps both representatives of a `Pairs (a.raw R s)`.
`a.Preserves R s` asks for the equivalence of membership in the two
spans `Comparison.germPairs`, including independent changes with zero
exponential germ. For any family $N$ realizing the common presentation
at this triple and good set of places, `toRow` transports along that
presentation equality. Its tests have the original pair of values, with
heterogeneous equality to account for the different presentation types.
Each of the two evaluations equals its own original value. The equality
between the first and second evaluations belongs to the subsequent
identity comparison.

The choice of the original presentation is part of this construction.
There is no invariance assertion for unrelated choices of ordinary
systems or test charts.

This is a derived formulation of the change of coordinates in
Mœglin–Waldspurger (2016), `moeglin-waldspurger-2016-twisted-stabilization-1`,
III.6.1 (1) and equivalence, p. 376, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`,
and `moeglin-waldspurger-2016-twisted-stabilization-2`, VI.5.6 (4)–(5),
pp. 698–699, and VII.5.9 (1), pp. 830–831, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
