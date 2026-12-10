# The two-block support polynomial in the universal Jacquet module

Let each inducing representation of a two-block p-adic general linear group
be an irreducible quotient of the increasing normalized segment induction
from an actual supercuspidal representative of the beginning of its segment.
Assume the segment degrees match the corresponding block sizes and the two
segments have the same cuspidal rank. The coefficient algebra is the algebra
of regular functions on the unramified characters of the common Levi.

`DiscretePairUniversalJacquetSupportStatement` applies the universal cut
polynomial `segmentPairUniversalSupportPolynomial` to the normalized Jacquet
action of `reverseFirstBlockScalar` at the uniformizer. For each universal
induced section, the resulting Jacquet class has a representative whose
quotient support lies in the opposite-radical orbit of the identity.

`discretePairUniversalJacquetSupport` first identifies the complex
specializations with the determinant-twisted block induction models. The
specialization of the universal cut polynomial then gives the polynomial in
`DiscretePairCommonLeviFibreStatement`. The Jacquet quotient map is surjective,
so the universal polynomial class has a preimage in the universal induced
module. Specialization descends through the Jacquet quotient and intertwines
the normalized Levi action. The preimage therefore has a supported
representative in each complex fibre.

`universalJacquetSupportFromFibres` lifts this support condition using a
cofinal sequence of compact open subgroups of the opposite radical. Its
Baire-space argument and the identity theorem for regular functions apply via
the rational character coordinates of the block Levi. This gives the
open-cell support needed in the denominator calculation for the simple-pole
assertion in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.4(i),
printed pages 611–612.
