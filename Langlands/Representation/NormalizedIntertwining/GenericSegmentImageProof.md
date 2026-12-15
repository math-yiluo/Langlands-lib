# Image of the generic segment reversal

The proof first obtains the square-integrable segment diagram from
`squareIntegrableSegmentDiagramReduction` using `normalizedCocycle`, `temperedHolomorphy`,
`unlinkedSpehPair` and `langlandsQuotientImage`.

It then applies `genericSegmentImageReduction` to the square-integrable segment diagram,
`segmentHeadProductIrreducible`, tempered holomorphy, the Langlands quotient image theorem
and `refinedIntertwiningAtPoint`.

The reduction replaces the repeated generic block by its square-integrable factors and
regroups the refined list into segments. The Langlands quotient image theorem supplies the
centered heads. Tempered holomorphy gives a regular value on the refined list, and the
square-integrable diagram identifies its image with the induced product of the shifted
heads. The pointwise comparison with induction in stages gives holomorphy of the original
reversal and transports the range equivalence for every choice of heads in the statement.
Irreducibility of the product then gives irreducibility of the original range.

This proves the image assertion preceding the Proposition in §I.11 of Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), printed p. 640.
