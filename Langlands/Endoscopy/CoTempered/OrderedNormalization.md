# The original paired Levi normalization in the ordered comparison

`Langlands.Endoscopy.CoTempered.OrderedNormalizationStatement` is an
internal specialization of the twisted endoscopic normalization in
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets*, arXiv:2410.13504v3, §1.10,
pp. 30–31. The source defines the paired operator by a trace identity
for matching Levi tests. The specialization makes the following
coordinates and hypotheses explicit.

## Target characters

A `Family` indexes admissible irreducible classes with complex weights.
Its `stable` distribution is the weighted sum of their characters.
`Family.full` sums the characters of the three-factor external tensor
representations with the same weights, using product Haar measure.
For second countable local groups the first conclusion identifies this
sum with the tensor of the three distributions on **all** tests.

In `Identity`, the first family realizes the chosen distribution on the
GL target. The two remaining families are the actual positive and
negative packets on the residual split. `ofPacket` uses their pairings
at the Arthur element and divides each by the corresponding index of the
identity subgroup. The trace on the source is `LeviIndex.pointTrace`
with the original `R.extension`, the original Haar measures, the
residual Arthur weights and the residual subgroup index.

## Hypotheses on the normalization

`Data` keeps the unpaired Arthur operator data over the common field
with its additive character. It specifies the GL standard sources,
involutions, signed action of the chosen lifts, and second countability
of the Levi factors. Each residual component has ordered cuts, grid
span, a rational product chart over the canonical topology on that same
field, and local transfer solutions. For every descended choice of GL
twists, Weyl element and signed cycle decomposition there must be cycle
blocks with the prescribed coordinates and `Identity`. The blocks
include the single-group transfer hypotheses.

`Identity` assumes the twisted endoscopic identity in charts reading
those coordinates, preserving multiplication and measure and conjugating
the given lift to the cycle action. The source test is unrestricted. The
target test is supported on the identity components in the last two
coordinates. Matching uses rational representatives of their residual
slices, with the raw transfer sums and stable orbital integrals realized
as GL tests on each row. The product orbital sums agree after multiplying
the source by `LeviIndex.ratio` to convert the row convention to the
subgroup convention. This formulation assumes the trace identity in
these coordinates. It does not deduce the normalization of an arbitrary
extension from its intertwining property.

## Conclusion for a parabolic

Given the rational orbital comparison, transfer matching comparison and
`TrivialEndpoint`, the second conclusion constructs an
`OrderedSwap.Parabolic` for every choice of reflections on the packet
table. Thus the residual geometry and the shifted orbital comparison
required by the exchange follow for the original operators. There is no
assumption of their scalar action on the induced summands.
