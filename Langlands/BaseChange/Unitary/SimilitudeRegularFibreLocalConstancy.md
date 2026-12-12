# Local constancy of regular similitude orbital sums

Fix a regular semisimple base point, normalized orbital data for its
ordinary stable and twisted norm fibres, and two Schwartz–Bruhat functions.
In an open neighbourhood of the base point, there are normalized orbital
data at each parameter with termwise integrability and the same two sum
values. This applies in particular on the regular elliptic locus.

The neighbourhood in `SimilitudeFibreSumsOnCentralizer` gives equal sums
at \(u^d\gamma\) for small centralizer points \(u\), using the transported
reference Haar measure. Small roots in the regular centralizer show that
these translates cover a centralizer neighbourhood of \(\gamma\).
`SimilitudeRegularCentralizerSlice` shows that their conjugates cover a
neighbourhood in the similitude group. The final change of parameter uses
`SimilitudeStableFibreTransport` to carry the normalized measures along
the conjugation while preserving both integrability and the sums.
