# From a signed trace comparison to Selberg moments

For fixed covering data, finite completions, quotient measure and finite set
$V$ with tame complement, `KPTraceCoverData.HasSignedTraceComparison` asks
for the following comparison. Given the compatible local splittings and the
covering measures at $V$, choose ordinary measures there, an archimedean
Haar measure and a single archimedean place model. For every split pair
whose signed `placeMass` for `unitaryLaw` vanishes, there must be a genuine
discrete trace comparing with the signed ordinary trace for all matching
finite tests. `HasNormalizedComparison` permits a common nonzero change of
scale and a correction by fixed character pairs and unitary lines.

`kpRankTwoSelbergMoments_of_signed` derives the mixed moments assuming this
comparison for nonempty $V$ with tame complement and the ordinary fixed-level
trace-class statement. The argument uses the operator factorizations of
`KPRankTwoOperatorComparison` and the single-place detection method of
`KPRankTwoPlaceComparison`.

* Enlarge the exceptional set by a finite place, the nontame places, and the
  finite set for eventual nonvanishing of the spherical projection.
* Once the measures and place model have been chosen, `placeMass_unbounded`
  and `exists_kpSplitSignedOrdinaryTrace` produce a cancelling pair with
  nonzero trace on the prescribed cuspidal compression.
* Apply `exists_genuineMoments` with `kpRankTwoTamePowerAction` to the
  corresponding genuine trace. The discrete spaces and their unramified
  parameters are fixed before any finite isotypic models are supplied.
* For those models the genuine coefficients come from that expansion.
  `kpRankTwoOrdinaryMoments` expands the ordinary trace and
  `exists_kpLinearClosureTestProduct_factor` gives a nonzero scalar times
  the product of the ordinary local characters on the distinguished space.
* `KPRankTwoSelbergMoments.of_normalized` absorbs the comparison scale into
  the genuine coefficients and includes the fixed character pairs among the
  auxiliary terms. It retains absolute summability on the unitary lines.

The comparison hypothesis is independent of the chosen cuspidal realization.
This reduction does not assert the two analytic hypotheses.
