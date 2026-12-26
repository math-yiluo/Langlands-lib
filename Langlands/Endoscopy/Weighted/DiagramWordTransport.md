# Pinning transport before the root corrections

In the comparison of relative constants for Mœglin–Waldspurger I.6.3(13),
the geometric and dual corrections have to be constructed together. The
geometric point determines the scale of a row, and the dual point controls
its adjustment. This module starts with the uncorrected normalizer ratios
and constructs the two inputs of the signed model with one family of rows.

`Placement.GeometricWords` contains the two normalizers in reference
coordinates, the geometric point, a word law for the ratio, and the map
from the original group respecting pinnings and the twisted point up to
a torus shift. `Placement.DualWords` uses the opposite direction of
transport, with both maps of the dual groups, both Weil words and a
shift of the conjugator. The word laws here are `SignedAction.Words`,
such as those constructed by `Alignment.geometricSections` and
`Alignment.dualSections`. Regularity of the corrected cochains is required.

The two `change` lemmas read the resulting point equations by conjugating
the geometric point and by applying the Weil point change formula. For a
base-preserving twist and an action lifting on roots, `GeometricWords.invariant`
uses the geometric norm values and the Weil cycle to read the rows.
The shift disappears on evaluation because the roots kill differentials.
The two word laws supply fixedness modulo the respective differentials,
and the assumed ring maps for the scalar action fix $-1$.

The two `input` constructions now apply the scalar ratio identities,
producing signed cycles. `corrected`, `forward` and `backward` give the
word formulas and transports with agreement of rows by construction.
`GeometricWords.model` uses a logarithmic complex with surjective
exponential, a cup product, a cohomology evaluation, the coefficient
action laws and reflection tests on these cycles. `GeometricWords.pinned`
constructs `PinnedData` for this model given the Weil expansion, adapted
data and the two root product formulas. Applying `PinnedData.relative`
still requires its logarithm comparison, pairing and character hypotheses.
