# Weak approximation with prescribed finite-place conditions

Let $K$ be a number field and $d\in K$ nonsquare. Choose a nonempty finite family $r$ of distinct real places where $d$ remains nonsquare. Let $S$ be any finite set of finite places. At each $v\in S$ take a point $w_v$ of norm one in $K_v[\eta]/(\eta^2-d)$ with nonzero imaginary coordinate. The algebra may split at any of these finite places. Let $W$ be a neighbourhood of the tuple of their coordinates in $\prod_{v\in S}K_v^2$.

`Arithmetic.globalSamples` consists of the projections to the chosen real places of points $z$ in the norm-one torus over $K$ whose imaginary coordinate is nonzero and whose coordinates at $S$ lie in $W$. This uses `mapTorus` for both kinds of scalar extension. `globalSamples_regular` shows that every sampled real coordinate is regular. `dense_globalSamples` proves that these samples are dense in the **whole product** of the chosen real tori. In particular the result applies to mixed choices of central signs even when the central tuple itself has no global preimage.

## Proof

`dense_mixed` projects the dense diagonal of `Langlands.Global.denseRange_numberFieldFiniteCompletionDiagonal` to the chosen real embeddings and the completions at $S$. The projection is continuous. Surjectivity uses the surjections of the real completions onto $\mathbb R$ and arbitrary extension of a tuple from the selected places.

At a finite place `Cayley.inverse` recovers a parameter $b/(1+a)$ for the prescribed point $(a,b)$. The denominator of `Cayley.formula` is nonzero there. By coordinatewise continuity `finite_nhds` pulls $W$ back to a neighbourhood of the parameter tuple. This step allows a joint constraint on the finite places.

At the real places intersect a given nonempty open set with the open dense regular locus. The product of Cayley maps has dense range by `Cayley.denseRange_cayley` and is continuous. Its preimage therefore contains an open neighbourhood. Mixed approximation gives a single $x\in K$ in the two parameter neighbourhoods. The nonsquare hypothesis over $K$ makes `Cayley.point` defined at $x$. `atReal_point` and `atFinite_point` use `Cayley.map_point` to identify its localizations. Regularity at one of the chosen real places implies global regularity.

This application of weak approximation concerns a finite set of places. It imposes no integrality or orbit conditions at the remaining places.
