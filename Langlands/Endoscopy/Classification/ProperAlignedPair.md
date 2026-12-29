# A single pair in the ordered factors

`FactorPair` records how the one-block case of the induction in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §1.10 can occur in the ordered choices of §1.6. It distinguishes growth on the positive side (bit zero) from growth on the negative side (bit one). The presentation is at the actual upper key on that side. Its one GL block is the chosen upper twist of the original block, and its residual key equals the lower key on that side. The opposite key stays fixed.

## Construction

`PairAlignment.pair` assumes a `FactorCatalog`, alignment of the two upper and lower choices on each side and the rank restriction at the lower split even group of degree zero on the side receiving the pair. Start with a presentation of length one and an upper representative satisfying `Together` for the specified bit. Project it to the retained places. `Together.plus` and `Together.minus` compute the two untwisted multisets. According to the bit, apply `Aligned.growing` to one and `Aligned.unchanged` to the other. This gives a `FactorPair` with exactly the prescribed side.

## Degree induction

The sum of the upper factor degrees is the ambient degree. Thus the changing factor has at most that degree, and its proper residual has strictly smaller degree. For a nonzero class modulo the central relations, both factors are strictly smaller by `localFactors`. Consequently `FactorPair.realizes` obtains realization from compatibility at smaller keys and a separate input restricted to the zero class with equality of degrees. `LocalSystem.WordPacket.compatible` extracts the former compatibility from the relations in the smaller word packets. The construction leaves the equal-degree input and alignment hypotheses explicit.
