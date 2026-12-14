# Restriction of a Hecke character to rational tests

For a compact open subgroup $K$ with Haar measure $m$ on the ambient group, `rationalCorner` is the ring map from the rational level Hecke algebra to the complex Haar corner obtained by extending scalars and applying `LevelCorner.algEquiv`. It sends a function $a$ to its complex realization divided by $m(K)$. `rationalCharacter` restricts a complex algebra character of the corner along this map.

## Origin and proof

The normalization comes from `LevelCorner.toCorner_apply`. Inversion of the rational double cosets corresponds to the adjoint on the corner because the values and the normalizing constant are real. Hence any character respecting the adjoint sends inverted tests to conjugate scalars.

To prove `rationalCharacter_injective`, first pull two characters back through the same complex algebra equivalence. If they agree on rational tests, `span_range_changeCoefficientRing` implies equality of the resulting complex linear maps. Surjectivity then gives equality of the original characters.

For a smooth representation on which the corner acts on the fixed space by the given character, `rationalCharacter_integrated` identifies the integrated action of each rational test with its character value times the integrated action of the subgroup indicator. The proof uses `LevelCorner.toCorner_action` on the fixed vectors and `scalar_iff_integrated` to obtain the operator identity on the entire space.
