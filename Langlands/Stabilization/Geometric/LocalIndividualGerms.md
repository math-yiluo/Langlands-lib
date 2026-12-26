# Individual comparison on a stable auxiliary fibre

This module derives a local form of the cancellation argument in James Arthur,
*A stable trace formula III. Proof of the main theorems*, §3, pp. 35–38,
(3.5)–(3.7), in the weighted comparison coordinates of `ComparisonInputs`.
For a single Levi transfer indexed by $i$, write $T_i$ for its map on tests.
`individualDifference` evaluates
\[
 I(T_i^*\delta,f)-E_i(\delta,f),
\]
where $E_i$ is `AmbientTransfers.individual`, including its centre index.
Using this calculation for a nonprincipal row of Arthur's (3.2′) requires
identifying that row in this normalization and verifying the expansion and
upper term hypotheses below.

## Passage from the source

Insert a stable geometric distribution in component $i$ of the input family,
setting all other components to zero. `weightedFamilySum_single` computes both
the transfer and the weighted integral of this family. The descent law
`endoscopicIntegral_transfer` now gives `individualDifference_eq`, the negative
of `weightedDefect` evaluated on the transfer. This sign explains why a source
representative $u$ gives the auxiliary representative $-T_i u$.

For that last assertion on a singular fibre, `transfer_mem_source_fibre`
assumes the transferred rows on the common regular locus tend to `nearClasses`
of the source centre. The source Shalika projection then shows that a locally
vanishing source test pairs to zero with these rows eventually. Its transfer
annihilates the auxiliary singular fibre by `AuxiliaryCentre.distributions_common`.
Dualizing proves the support assertion, and `individualDifference_transfer`
combines it with the sign calculation.

## Cancellation and interpolation

`IndividualExpansion` assumes an eventual equality for each test on the
common regular locus. Its terms are a finite sum of ambient distributions,
`individualMiddle`, and the individual difference on the projected row.
There is no principal upper term. Each `IndividualGermTerm` carries a map
supported on a stable fibre at a strictly larger Levi and a comparison input
selected by the comparison domain. The transfer belongs to the geometric
source space by the image law. Hence `sourceStabilityLaws` and comparison
at that larger Levi kill the difference there. Summing proves
`individualMiddle_eq_zero` without comparison at the original Levi.

`IndividualTopTerms` gives two alternatives. Descent kills every ambient
coefficient, or the elliptic coefficients vanish and the test annihilates
the remaining distributions. Finiteness gives simultaneous eventual
vanishing. `IndividualExpansion.regular` therefore leaves only the projected
row. `AuxiliaryCentre.exists_interpolant` gives one linear choice matching
all singular values, which now matches nearby regular values for tests
satisfying the upper term condition. Conversely, `IndividualExpansion.singular`
uses `AuxiliaryCentre.singular_iff` to recover all singular values from such
regular agreement.
