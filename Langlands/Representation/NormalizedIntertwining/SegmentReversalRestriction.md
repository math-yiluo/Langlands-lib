# Reversal on the space of segment centers

In the diagram of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*,
§I.8 and §I.11, the segment offsets stay fixed as the centers vary.
`exists_segmentReversal_restricted_factorization` concerns a supplied
restriction of the normalized reversal to the centers. Each segment
carries a local presentation regular at its offsets, and the factorization
goes through specified equivalences of the local images with the ranges
of these regular local values. The theorem identifies the regular values
of the restricted reversal with the composition of the quotient to the
product of local images and the inclusion from it.

The full comparison gives the factorization at the points where the
original denominator is nonzero. The supplied restriction is a witness of
`IsRestrictionOf`, which provides continuity of the parameter map and
density of the pulled-back nonvanishing locus of the full denominator in
the centers. The proof compares the restricted numerator with its
denominator times the fixed compact-chart map on this dense set. Both
sides have entire coefficient expansions on each fixed chart vector. The
identity theorem extends the equality to every center. At a regular point
of the restriction its denominator can be cancelled.
