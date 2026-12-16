# Affine morphisms bounded by a divisor

For $\xi: Z\to X$ and ideal sheaves $J,I$ on $X$, `IsBoundedMap ξ J I`
means that $\xi$ is affine and the following holds on some affine open cover of
$X$. On a member $U$ write $B=\Gamma(U,\mathcal O_X)$ and
$C=\Gamma(\xi^{-1}U,\mathcal O_Z)$. The map $B\to C$ is injective, and $J(U)$
has a generator $d$ regular in $C$ such that $dC\subseteq B$ and $I(U)$ is the
contraction of $dC$ to $B$. This is the scheme version of `IsBounded` in
`NormalizationModuli.BoundedAlgebra`.

## Ideals and base change

`IsBoundedMap.numerator` identifies $I$ globally with the ideal of the
scheme-theoretic image of the inverse image of $V(J)$ under $\xi$. The proof
computes extension and contraction of ideals on the indicated affine opens.
In particular $J\subseteq I$ and their extensions to $Z$ are equal by the
Galois connection. The local quadratic identity gives $I^2=JI$. The denominator
is regular on $X$ by injectivity and regular on $Z$ by hypothesis. The local
equation criterion thus gives effective Cartier ideals on both schemes.

`IsBoundedMap.pullback` concerns a cartesian square over $a:X'\to X$. Assume
that the extension of $J$ to $X'$ is effective Cartier. On affine charts over
$U$ its specified equation is regular by `regular_of_le_span`. The section
rings form a pushout by `isPushout_app`, so `IsBounded.pushout` identifies the
new contraction of the extended denominator ideal with the extension of $I$.
If the denominator ideal is also Cartier on $Z\times_X X'$, the same argument
shows that the new map is bounded by the extended ideals.

## Unique lifting

For $g:W\to X$ such that $J\mathcal O_W$ is effective Cartier,
`IsBoundedMap.existsUnique_lift` proves that a unique lift to $Z$ exists if
and only if $I\mathcal O_W\subseteq J\mathcal O_W$. Necessity follows from
equality of the two ideals on $Z$. For sufficiency, work on affine opens of
$W$ mapping into the chosen charts of $X$. The inclusion puts every numerator
in the ideal of the pulled back equation, which is regular. The ring lifting
criterion in `BoundedAlgebra` gives a unique extension of the map on sections.
Passing to spectra gives a local lift. Any global lift has the same restriction
by uniqueness on sections. This proves uniqueness on every such $W$. On
intersections in the open cover the Cartier hypothesis persists by flat
pullback, so uniqueness there makes the local lifts agree. Gluing proves
existence.

Applying this criterion in both directions gives `existsUnique_iso` for two
bounded maps with the same ideals. Applied to the fibre product in the base
change result, this gives `existsUnique_pullback` for a bounded map on $X'$
with the extended ideals when the denominator remains Cartier on the fibre
product. These statements keep track of the actual maps between source schemes.
