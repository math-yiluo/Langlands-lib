# From diagonal coefficient comparisons to the local identity

`MatchedPlaces` uses the tests in `TracePlaces` of `DiagonalTraceComparison`. Fix the jet order $N$ and section degree $m$. For each section tuple in the prescribed transverse locus with retained order at most $|I|N$, take any branch list and any represented integral regular parameter. Require `TraceMatches` at

$$d=\lfloor m/2\rfloor\,\mathrm{projectionDegree}$$

for every finite lift over the function fields chosen in `DiagonalFields`. The comparison uses the Borel measurable structure on the real vector space. The exponent convention gives half the projected degree for even $m$.

The prime hypothesis makes the Weyl group order a unit in the constant field. Consequently `finiteLift_nonempty` produces a lift of the section tuple over those fields. Applying `traceCounts_of_matches` to this lift with the branch partition proves `MatchedPlaces.tracePlaces`.

`LocalData.standard_of_matchedPlaces` assumes the local face models, the simple base transfer at auxiliary places and the availability of these comparisons at arbitrarily large $m$. More precisely, for each admissible covering degree, jet order and lower bound on $m$, the hypothesis supplies one such $m$ and one residue cardinality threshold. Above it the comparisons must hold over the indicated unramified stages with the infinity Cartan condition and the prescribed splitting degree. The choice of $m$ can in particular be restricted to even degrees when verifying this hypothesis.

The proof supplies the transverse moment from `TransverseMomentProof`, uses `placeComparison_of_tracePlaces` and then applies `standard_of_placeComparison`. This yields the standard identity over the original field with no cardinality restriction there. The local model and transfer hypotheses and the two geometric trace comparisons are inputs to this implication.
