# Comparing the characters on the cocenter

`characterComparison_spec` proves
[`CharacterComparisonStatement`](CharacterComparison.md).
The reduction to continuous cocycles uses the cocenter even when a
presentation in `Pairs` is given on some other torus.

## Naturality on the two lattices

The map from the cocharacter lattice of a torus to its fundamental group
intertwines the two Galois actions. Consequently precomposition takes the
fundamental-group cocycle to a cocharacter cocycle. `torusFundamental`
identifies the two composites on cocharacters for any map of tori.
Apply naturality of the transfer-factor correspondence, then compatibility
of the comparison of rational points with the map of tori. This gives
`TorusPullbackAgreement` where the restricted parameter is continuous.
Only this restricted parameter is evaluated by the continuous law.

## Presentations at a z-extension

For a continuous presentation, `characterExtension_spec` supplies the
evaluation formula on the covering group $J$ and surjectivity of
$J(F)\to G(F)$. This proves equality downstairs. In the other direction
the same theorem supplies the presenting parameter at every extension,
so forgetting its continuity gives `Pairs`.

For an arbitrary presentation choose a z-extension and write $q:J\to T$
for the cocenter. Since the derived group is simply connected,
`weilPullback_spec` gives a continuous cocycle $b$ on $T$ pulling back
to the given parameter on $J$. The presenting map $f:J\to U$ factors
as $g\circ q$. If $c$ is its presenting cocycle, then $g^*c$ and $b$
agree after restriction along $q$ by functoriality of $\pi_1$.
The surjection $\pi_1(J)\to\pi_1(T)$ from `cocenterClasses` makes this
restriction injective on cochains. Thus $g^*c=b$, and pullback agreement
computes the character of $c$ on the image of $T(F)$. Evaluate at a lift
in $J(F)$ of each rational point downstairs to conclude uniqueness.

## Matrix representatives

Use `RealizesCharacters` to replace the pinned class evaluation by the
character of the fundamental-group parameter. The embedding of the
centre in the matrix chart is injective, hence a representative fixes
the entire cochain. The normalization is involutive in each convention,
so the assertion and the uniqueness implication for `Pairs` give the
corresponding conclusions for `Omega`.
