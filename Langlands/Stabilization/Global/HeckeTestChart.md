# The adelic tests in the coordinate of the twist

`HeckeTestChartStatement` compares the domain of Arthur's (3.2.3)
(*The endoscopic classification of representations*, §3.2, pp. 134–136)
with the tests for applying the spectral identity of Mœglin and Waldspurger
(*Stabilisation de la formule des traces tordue*, vol. 2, X.8.1 (2),
p. 1241). This is an internal comparison of the two Lean descriptions.

The chart uses the coordinate \(x\mapsto x\theta\). It specifies the same
automorphism, infinite compact and outside levels on both sides. It requires
the automorphism to carry the infinite compact onto itself and to act on
the finite factor by a continuous homomorphism. The choice of trivial central
subgroup, as on Arthur's p. 136, is explicit. Every character of that subgroup
is trivial, and compact support modulo that subgroup is compact support.

The conclusion identifies the underlying functions. `HeckeData.HasBound`
uses the spans of the functions of \(k\) obtained by translating and
evaluating at each \(x\). `AdelicTwist.Test` uses the spans of functions of
\(x\) obtained by fixing \(k\). The lemma `HeckeStage.finite_rows_iff_columns`
proves that finite dimensionality is equivalent in the two descriptions.
Indeed the dual of the span of the rows maps to functions of the row index
by evaluation on each row. Its image contains every column. Interchanging
the indices gives the converse. On the left, inversion of the argument
turns the right translates of \(x\mapsto f(x^{-1})\) into left translates
of \(f\). On the right, preservation of the compact identifies the two
translation sets. At finite places one can intersect the prescribed compact
open, the left level and the inverse image of the right level.

For each test the statement gives both level membership and the unit
condition off every sufficiently large finite set containing the prescribed
bad places. It assumes `HeckeLevelsStatement` for level membership and
`AdelicUnitTestStatement` for the shape of the omitted factors. The compact
open supplied by `AdelicLevels.away` at the empty set maps onto the full
outside subgroup, giving the compactness needed in the second assertion.
