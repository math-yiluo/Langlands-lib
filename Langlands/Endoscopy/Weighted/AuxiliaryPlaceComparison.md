# Two scalar tests for an auxiliary place

This is a conditional reduction of the local comparisons used for peeling
in Halleck-Dubé, *arXiv:2611.26750v1*, §16.4, especially Lemmas 16.17
and 16.22. It uses `AuxiliaryPlace` with a common finite quotient of the
two local Galois groups. A representative \(Z\) of the additional
regular parameter is fixed throughout.

* `CommonMass` prescribes the same nonzero unweighted mass on the
  original family with its induced character and on all the induced
  families with coefficient one. These include the rows needed only
  inside proper Levis.
* `CommonRootValue` prescribes a single scalar for the weighted value
  on the smallest Levi containing the exceptional root, on the original
  family and on precisely the induced systems in which that root occurs.
  The scalar already incorporates the length of the projected coroot.

If all roots outside \(S\) evaluate to units, `comparisonOfUnit` needs
only `CommonMass`. The condition persists on enlarging \(S\) to \(M\)
and on restricting to each induced system. Constant heights on support
give the base comparison.

For a transverse pair \(\pm i\) outside \(M\), `segmentOfTransverse`
applies the original height theorem to the image parameter and
`InducedDatum.segmentBlock_of_transverse` separately to the top and
lower rows. `comparisonOfTransverse` then uses `comparisonOfSegment`
to obtain the full comparison, including the nonvanishing used in
cancellation. Both scalar tests are inputs in this case. The module
does not evaluate either scalar, deduce the individual valuations from
resultants, or assume a weighted comparison on the other Levi faces.
