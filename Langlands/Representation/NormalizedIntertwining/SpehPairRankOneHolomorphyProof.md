# Rank-one reduction for the holomorphy of a Speh block exchange

The proof follows the first paragraph of Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, §I.6.3, printed p. 622 (`moeglin-waldspurger-1989-residual-spectrum`).
The theorem `spehPairRankOneHolomorphy` establishes `SpehPairRankOneHolomorphyStatement`
using the image assertion of `strictLanglandsQuotientImage` for strictly decreasing
real exponents. The two coarse blocks are supplied as ranges of centered reversal
operators. The hypotheses give holomorphy of every exchange of one twisted
square-integrable constituent from each segment.

`centeredSegmentInclusion_of_range` applies the quotient-image theorem to the
decreasing centered exponents of each segment. It identifies the given range with
the Langlands head, certifying the corresponding Speh datum. The range inclusion
composed with the reversal shape equivalence embeds the coarse block into the
product with increasing exponents. Smooth duality turns this embedding into a
surjection from the descending centered product of the dual constituents.

`normalizedHolomorphic_of_reversedSegmentExchanges` applies the inversion criterion
of `HolomorphyFromRankOne` to the fine permutation. A fine inversion for the
block exchange consists of one position in each of two inverted segments. The
coordinate of a fine position is the center of its segment plus the centered
exponent of its reversed index. The rank-one holomorphy premise therefore applies
to every fine inversion.

`normalizedHolomorphic_of_centeredSegmentRefinement` twists the segment
inclusions and uses induction in stages to compare the coarse and fine standard
integrals. The induced comparison maps give an integral square with fixed maps
on the compact charts. `normalizingFactors_eq_of_centeredSegmentQuotients` uses the
centered quotient data for the Speh blocks and their smooth duals to express the
coarse local factors as products of the fine factors. This identifies the
normalizing numerators and denominators on the affine parameter slice. The affine
descent theorem then gives the required regular presentation.

For two segments, the coarse transposition has the unique inversion \((0,1)\).
The shifted pair parameters in the statement range over the two centered lists.
Transport from the indexed segment shapes to `Shahidi.twoBlocks` expresses the
conclusion in the statement's original block data.
