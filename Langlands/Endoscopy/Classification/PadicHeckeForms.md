# From the ordinary trace to invariant forms at a p-adic index

`PadicHeckeFormsStatement` is a conditional deduction for the original packet table. It follows the order of the late argument in Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, §8.4, (8.4.1)–(8.4.10). The co-tempered auxiliary rows use the dual packet construction in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem 5.4.1. Testing positivity by products of squares is a derived criterion.

The five general hypotheses concern local sign and generation (`LatePositiveStatement`), assembly (`LateAssemblyStatement`), passage to the ordinary class and its discrete trace (`LateHeckeFibreStatement`), the stable terms (`LateStableValuesStatement`) and their evaluation (`LateStableEvaluationStatement`). At a p-adic index `PadicAt` provides local relations and positivity for parameters outside `GlobalCase`. The latter case consists of positive degree, non-tempered parameters with distinct good blocks and no paired remainder.

For each parameter in this case `SquareSources` asks for simple lifts, auxiliary places and assigned dual rows with `SourceActions` on the tempered sources, including the determinant compatibilities in even orthogonal type. For every assembly on these sign-defined places, `HeckeTests` requires the following data.

* An ordinary `HeckeSetup` with its smaller-degree hypotheses, separation, analytic, stabilization and inducing data, and pair factors with signs and `Late.OddPairs`.
* Local transfers satisfying both point character relations at the auxiliary keys.
* The `SquareTests` matching and stable evaluations on products of identity squares with those same transfers. These include the simple or supplementary comparison and the dictionaries for the other stable terms.

These are substantive remaining hypotheses. In particular the statement does not construct the simple lifts or the matching global tests. The immediate output is the late `SquareInput` for the row normalization. The packet table is unchanged, so the unitary stage holds for `L.claims C` itself. Each occurrence has an irreducible admissible model with an invariant positive form and pullbacks to irreducible representatives as in `OccurrenceForms`. Neither a final spectral comparison nor a same-degree exhaustion formula is used as a hypothesis.

For the sum of the two planes on split $\mathrm{SO}_5$, `PairedModels` ensures membership in `GlobalCase`. Together with the two range exclusions this identifies a degree-four application outside both special ranges. The assertion there uses `PointCharacter` and `SquareSources` for this single parameter and yields forms for every occurrence of its packet.
