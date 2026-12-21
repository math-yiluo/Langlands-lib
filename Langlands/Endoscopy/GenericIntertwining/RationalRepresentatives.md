# Relative Weyl representatives and the three cocharacters

For a split torus inclusion `i`, `RationalWeyl.Representative` is a
rational normalizer point in an open subgroup $K$ representing a specified
relative Weyl class. `Level.choose` uses the Weyl representative property
of the level. The choice need not be pinned or multiplicative.

Let $s,t,e$ be the three cocharacters in the middle frame and $x,y$ two
relative Weyl classes. Use $x^{-1}s,t,ye$ for the source, middle and
target cocharacters, composed with the torus inclusion. For any such
representatives, `Representative.conj` identifies conjugation on
cocharacters with the relative Weyl action by passing through the
quotient of the normalizer. Applying this identity and cancelling the
inverse actions gives `Representative.positions`.

Given `BlockPairings` and a `Level`, `BlockPairings.first` and
`BlockPairings.second` use the resulting positions to build lifts of the
actual dynamic parabolics. `BlockPairings.positions` and `BlockPairings.mem`
record their positions and membership in $K$. Their composite with a
right Levi correction also belongs to $K$ if the correction does.

This is a construction for the representative calculations in AGIKMS,
arXiv:2410.13504v3, §1.7 pp. 23–24 and §2.3 p. 41. If the outer
parabolics are prescribed in advance, one must identify their
cocharacters with the two transported ones.
