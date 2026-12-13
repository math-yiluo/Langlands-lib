# Choosing the tests inside the association neighbourhood

`Langlands.Shimura.ClozelPadicPlace.harrisClozelLocalReduction` proves
`HarrisClozelLocalReductionStatement`. Fix the field data, rank, representation,
intertwiner and two Haar measures of `HarrisClozelTwistedTraceNonvanishing`.
Apply the trace premise with the general linear Haar measure to obtain a regular
point \(\delta\). Apply the association premise with both measures to this same
point. It gives an open neighbourhood \(U\) of \(\delta\). The trace premise now
gives a test \(\varphi\) supported inside \(U\), regular-supported and of nonzero
twisted trace. Its support inclusion lets us take the associated unitary test
\(f\) from the second premise. Returning this pair preserves the two properties
of \(\varphi\) and the association identity for the original measures.

Both local inputs are hypotheses of this theorem. The order of choices implements
the use of Lemme 4.10 (printed p. 128) after (4.21) in the proof of Proposition 4.11
(printed pp. 129–130), with association as in (4.15)(i) (printed p. 125), in
L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), `clozel-1991-selfdual-galois`,
SHA-256 `9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
