# Test actions with an outer shift

`ShiftedStageCompressionStatement` compares the integrated twisted actions in
two compact pictures. It uses the nested rational Levi data, full height
lattices, ambient admissible character and the specified inner section model
at the parameter $\nu$. The map `pull` is dual to the linear projection of
heights from the smallest Levi to the intermediate Levi.

For any two weight blocks at the same open subgroup, there is a linear
isomorphism $i$ of the full fixed spaces given on the compact subgroup by
evaluation of the inner section at one. It works simultaneously for every
outer parameter $s$ and every test function. Given a factorization through
the composite block of the integrated action at $\nu+\mathrm{pull}(s)$, there
is a factorization through the outer block of the integrated action at $s$.
On these blocks, $i$ conjugates the outer action to the composite one times
the phase at $s$ of the intermediate height of the inner twisted origin
`Q.L.chart.j 1`. Both factorizations apply to all compatible choices of
restriction and induced action. Neither parameter has a regularity requirement.

This is an internal transitivity statement for the specialization in rational
descent. The ordinary action is compatible with the linear projection of
heights. Evaluating the twisted action also uses the image of the inner
origin, which accounts for the phase. At $s=0$ this recovers the test action
comparison in `StageCompressionStatement`.
