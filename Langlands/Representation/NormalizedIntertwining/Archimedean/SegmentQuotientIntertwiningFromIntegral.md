# The pointwise segment-quotient comparison from the convergent integral

The comparison in Mœglin–Waldspurger (1989), §I.10, printed p. 639,
combines the image of the segment reversal, compatibility of the
intertwining integral with induction in stages, and multiplicativity of
the normalizing factors as in §I.2 (5).

`SegmentQuotientIntertwiningAtPointFromIntegralStatement` gives the
pointwise theorem from three hypotheses. Segment realization gives the
value of the reversal used to align the source embeddings. The
convergence-chamber comparison gives the integral square and prescribes the
image of the induced source embedding. Real Langlands quotient uniqueness
allows the real scalar comparison for every admissible choice of parameter
list. The complex scalar comparison uses complex parameter uniqueness.

The proof applies `exists_segmentQuotientUnnormalizedPresentation` to
transport the fine presentation along the reversed segment parameter.
The scalar comparison identifies the two normalizing numerators and
relates the normalizing denominators by a nowhere zero entire multiplier.
Then `segmentQuotientIntertwiningAtPointReduction` aligns the source
embeddings and descends the normalized presentation. Dividing by its
denominator at the point of holomorphy and rescaling the target embedding
by the value of the multiplier gives the asserted relation of values.
