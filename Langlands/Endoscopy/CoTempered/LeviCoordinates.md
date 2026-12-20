# Levi coordinates for the two factors of a self-map

AGIKMS, Theorem 6.5.1, pp. 114–118, uses the normalized operator into the
Weyl translate and then identifies the inducing representations at zero.
The paired Levi action in Lemma 6.3.1, pp. 106–107, is written in product
coordinates. `LeviCoordinates` relates these descriptions in the normalized
section model of `Classification.ParabolicModel`.

Let $e:M\simeq N$ be the change of coordinates on the Levi, let $Q$ be $P$
reindexed by $e$, and suppose the lifts have the same representative in the
ambient group. A lift is determined by its representative because its action
becomes conjugation after the injective Levi inclusion. Thus `ofReindex`
can identify the second lift with the reindexing of the first. Given an
equivalence $T:\pi\simeq\sigma\circ e$, it uses `indReindex` on sections and
`translated` on the Weyl translate. Both changes apply $T$ to values at the
original argument.

Write $S$ and $D$ for these two changes of sections. If $R$ and $a$ are the
normalized map and the inducing identification in the second coordinates,
`operator` has normalized part $D^{-1}RS$ and extension $T^{-1}aT$. Consequently
`normalized` identifies the normalized maps and `injective_iff` transports
injectivity in both directions. For any translated section $f$, `identify_eval`
computes the induced extension after $S$ at $z$ as $a((Df)(z))$. Applying this
identity to the output of the normalized map gives `selfMap`, the equality of
the full self-maps after transport. This argument uses the given normalization
and extension and introduces no further scalar.
