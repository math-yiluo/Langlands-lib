# Normalizing factors under segment refinement

For a permutation that moves whole segments, each coarse inversion gives
every pair of positions in its two segments. The fine parameters use the
reversed order inside each segment. Reversing both finite index sets in
each rectangular product recovers the constituent parameter differences
of the centered quotient data.

`normalizingFactors_eq_of_segmentPairProducts` applies this reindexing at
the spectral differences and at their translates by `1`. The L-polynomial
product at the translated differences gives the numerator. The product at
the differences, multiplied by the epsilon monomial product, gives the
denominator. This is the factor comparison after induction in stages in
Mœglin–Waldspurger (1989), §I.8, p. 634.

`normalizingFactors_eq_for_centeredSegments` applies this comparison to
certified factors. Each fine pair over the same coarse inversion uses the
same discrete-series pair, so uniqueness identifies the fine polynomials
and epsilon data with those at the first two positions. The centered
quotient and smooth-dual quotient products then give the coarse factors.
If every inverted fine difference has real part greater than `-1`, adding
`1` sends the evaluation point `q^{-s}` into the open unit disk. The
nonvanishing theorem for square-integrable pair polynomials gives
nonvanishing of every factor in the common numerator.
