# Transverse roots in induced systems

This module derives the restriction step in the local comparison of
Halleck-Dubé, *arXiv:2611.26750v1*, Lemma 16.22, pp. 160–164,
especially the distinction on p. 163 according to membership of the
exceptional pair. The input is the valuation pattern of the individual
roots. The deduction of that pattern from (16.4.4) lies outside this step.

Let \(Z\) represent the regular parameter on \(S\). `ToralPoint.UnitOutside`
means that every root outside \(S\) evaluates at \(Z\) to a unit. With a
transverse pair, the valuations on \(\pm i\) instead equal one. Enlarging
\(S\) preserves the unit condition, and preserves transversality when
\(i\) remains outside. For an induced system the character lattice map
preserves root evaluation after precomposition. It respects opposites by
linearity and injectivity of the root map. Thus either the induced system
contains both exceptional roots, with exactly the same valuations, or
every root outside its base subsystem evaluates to a unit.

`InducedDatum.segmentBlock_of_transverse` uses `ParameterRestriction.map_rep`
to work with this very representative. If the pair is present,
`LocalLieFamily.segment_of_transverse` gives the height segment and
`InducedDatum.corootPoint_val` identifies its direction in the common
Euclidean space. Otherwise `constantOfMass_of_unit` gives constant heights
on support. The mass in either case and the value in the smallest Levi
containing the pair when present are explicit hypotheses. The argument
applies to arbitrary class coefficients.
