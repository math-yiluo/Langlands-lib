# Naturality of the lifted opposite induction comparison

In the setting of `OppositeInduction`, suppose the connected comparisons for two
inducing representations form a commutative square on the first summands. This is
the naturality input from the comparison of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem B.2.3(5),
expressed using terminal models at fixed degrees.

`TerminalData.mapModel_inc` shows that a map respecting first inclusions continues
to do so after signed duality, with the connected functor acting on the map of first
summands. It evaluates the naturality of the restriction isomorphism on the inclusion.
`compareIso_natural` combines the two inclusion squares and the connected square
using `compare_natural`. Equivariance then determines the square on the translate.

For a connected Levi, `Parabolic.oppositeInside_natural` applies this result using
extension by zero on both sides. For an exchanged Levi pair,
`Parabolic.oppositePair_natural` assumes that $f:A\to A'$ induces the given map
$a:B\to B'$ on first constituents. `inducedPair_inc` supplies the source inclusion
square. For the target, first apply `mapModel_inc` on the Levi, then
`inducedPair_inc` for the opposite parabolic. With $T_G,T_M$ the signed functors
and $e_A,e_{A'}$ the full comparisons, the conclusion is
$$
 e_{A'}\circ T_G(I_R(f))=I_Q(T_M(f))\circ e_A.
$$
The assumption on $f$ concerns the chosen inclusions. It is needed here to formulate
the connected square using a single map $a$ on the first constituents.

`oppositePairIso` assembles the squares into an isomorphism of functors on
any parameter category carrying families of full and connected Levi objects
with compatible first inclusions. The connected input is a natural isomorphism
on the same parameter category. Its naturality and the compatibility of the
inclusions give exactly the two hypotheses of `oppositePair_natural` on each map.
