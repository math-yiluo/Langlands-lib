# The segment diagram for square-integrable blocks

`Langlands.NormalizedIntertwining.squareIntegrableSegmentDiagram` proves
`SquareIntegrableSegmentDiagramStatement` from `GenericSegmentInputs`, the
square-integrable case of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§I.8, Lemma (ii), pp. 633–638.

For each irreducible unitarizable square-integrable block, take a segment
image \(J_i\) isomorphic to the range of the normalized reversal at the
centered segment parameters. Assume that \(\sigma\) preserves order within
each segment. At \(s\), the real parts of the earlier minus later coordinate
differences must exceed \(-1\) both for the permuted expanded parameter
\(\lambda'(s)\) and for \(s\) itself.

The theorem gives injections \(E(t)\) from the induction of the \(J_i\),
represented by a single linear map in the compact charts. Their ranges
agree with those of the within-segment reversal whenever it has a value.
The diagram commutes wherever all six indicated families are holomorphic.
At \(s\) all six are holomorphic, the composite for \(w w'\) has image
equal to that of \(E(s)\), and the operator induced by \(\sigma\) on the
segment images is nonzero.

## Proof

Apply `squareIntegrableSegmentDiagramReduction` with `normalizedCocycle`,
`temperedHolomorphy` and `unlinkedSpehPair`. For its fourth argument,
`langlandsQuotientImage_of_temperedHolomorphy` applied to the same
`temperedHolomorphy` gives the Langlands quotient image theorem.
The reduction uses all four results in `squareIntegrableSegmentRangeReduction`
to identify the image of the composite at \(s\). It then applies
`squareIntegrableSegmentDiagram_of_range` to that equality, the cocycle
relation and tempered holomorphy to obtain the full diagram.
