# Stable orbital sums on a multiplier chart

`ChartOrbitalFamily.stableLinear_eq_chart` combines disintegration of single
orbits with the finite partition by ambient classes in the comparison of
Clozel (1990), §6.1, pp. 282–285. It assumes that the chosen ambient
representatives lie in the chart and that the chart representatives have
the centralizer normalization induced by disintegration. This last condition
is expressed by equality of measures pushed into the ambient group.

For a conjugator $g$, `intersectionConjugate` pushes the intersection Haar
measure forward by $t\mapsto g^{-1}tg$. By the transport property of the
disintegration this is also the pushforward of the fibre centralizer Haar
measure. The fibre centralizer equals the chart centralizer at the conjugate
point. Closed embeddings make the pushforwards injective on measures, so the
centralizer measures agree. The two chart Haar measures agree by their common
level normalization. Uniqueness of compatible quotient measures now identifies
the two fibre integrals and transfers integrability.

Apply the single-orbit sum formula to the conjugators of each fibre of the
index map. The chart test on that fibre evaluates to the test at the
corresponding twisted conjugate in the chart. The ambient quotient measure
also agrees with the prescribed one by uniqueness. Summing over the finite
partition yields the stable sum identity, with weight one on every class.
