# Irreducibility of induction from essentially square-integrable blocks in a strip

Let `π` be blocks of a shape `B` of `GL_N(F)`, `N > 0`, each irreducible and square-integrable
modulo the center after removing a real exponent: `|det|^(-e i) ⊗ π i` is square-integrable
(`IsSquareIntegrable`). The main result is that the normalized induction
`induced T B π s` is irreducible at every parameter `s` with
`|Re(s i - s j) + (e i - e j)| < 1` for all `i`, `j`.

## Results

- `isUnitarizable_of_isSquareIntegrable_of_isIrreducible`: an irreducible representation
  that is square-integrable modulo the center is unitarizable. This applies
  `HarishChandraSchwartz.isUnitarizable_of_isSquareIntegrable` with a Haar measure on the
  group modulo the center.
- `realPowerTwist_complexTwist` and `norm_determinantComplexPower_sub_re`: removing the real
  exponent `e + Re s` from the complex twist by `s` of a representation gives the unitary
  twist by `s - Re s` of the removal of `e`. Since `|det|^(s - Re s)` has modulus one, the
  twisted blocks are unitarizable after removing the exponents `e i + Re(s i)`.
- `essentialExponentData` and `essentialExponentData_exponent`: the corresponding exponent
  data, with exponent `e + Re s`.
- `unitaryExponentRankCast` and `unitaryExponentRankCast_exponent`: transport of exponent
  data along an equality of ranks.
- `blockSegmentDatum` and `blockSegmentDatum_induced_iso`: the segment product datum of
  blocks with prescribed segments of matching degrees. Its induced representation is the
  normalized product induction of the blocks.
- `essentiallySquareIntegrable_induced_irreducible`: the irreducibility statement above.

## Proof of the main result

The twisted blocks `|det|^(s i) ⊗ π i` are irreducible and essentially square-integrable.
By the classification of essentially square-integrable representations
(`segmentEssentialSquareIntegrableClassification`), each is the head of a segment `Δ i`.
The real exponents of the twisted blocks are `e i + Re(s i)`. They differ pairwise by less
than one, so no two segments are linked (`segmentHead_not_linked_of_abs_exponent_sub_lt_one`).
By the irreducibility criterion for products of segment heads
(`segmentHeadProductIrreducibility`), the product of the segments is irreducible. That
product is the induced representation, by `blockSegmentDatum_induced_iso`.

## Origin

This follows Zelevinsky's irreducibility criterion: a product of segment representations
is irreducible when no two segments are linked (A. V. Zelevinsky, *Induced representations
of reductive p-adic groups II*, Ann. Sci. ENS 13 (1980), Theorem 9.7, printed page 199).
Square-integrable blocks whose real exponents differ by less than one give unlinked
segments.
