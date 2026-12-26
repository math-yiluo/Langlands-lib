# Proof of the proper and identity decomposition

`leviDatumRows` proves `LeviDatumRowsStatement`, the separation of the
terms used in (10.9) and (10.13) of Arthur, *A stable trace formula I.
General expansions*, pp. 135 and 140, with the weighted orbital
specialization on pp. 135–136.

For every selected proper datum, pull the finite support on pairs back
along the injection of that fibre. Form the finite disjoint union of
these fibre supports and forget the selection witnesses. This map is
injective and its image contains the support of the weighted function
multiplied by the indicator of the selection condition. Summing over
that image and using the finite sum formula for a dependent pair gives
the required sum over the selected proper data.

The full label set is a disjoint sum. The second summand is empty for
a non-quasi-split group and a singleton for a quasi-split group. Its
weight is one, so its contribution in the latter case is exactly the
sum over the subtype of the identity domain. Pulling back the finite
support along the subtype inclusion also proves support on this row.

For the orbital application `leviWeightedTerms` gives the support of
the proper products including the endoscopic weight. Nonvanishing of
that weight recovers the hypothesis on products before weighting.
The same theorem gives the support on the identity domain. Apply the
decomposition with every proper datum selected, then use the equality
and the quasi-split specialization of `leviWeightedTerms`.
