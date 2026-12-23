# The tempered induction step at a proper presentation

`InducedStageStatement` gives the conclusion of `LocalSystem.Early.tempered` at one parameter with a distinguished proper presentation \(q\). It also identifies the occurrence correspondence realized by the operators at \(q\). This is a conditional application of `SinglePairStatement` and `CentralExchangeStatement` to the local packet and intertwining conventions of AGIKMS, §§1.5–1.6 and §1.10. Appendix D concerns the removal of a scalar in the supported comparison used here.

Fix a local system \(L\), comparisons \(C\), an index \(G\) and a tempered parameter \(\phi\). The induction hypothesis is `(L.claims C).Below G`, indexed by strictly smaller standard degrees. Use the table, transfers and operators of \(L\) throughout. In addition to `Presentations` for \(q\), `InductionInput` asks for the following data.

* The presentation is proper and inserts at most one pair of good type. The inductions at distinct residual classes are disjoint and the induced labels agree with the assigned packet up to renumbering.
* If there is no inserted good pair, one can use preservation of block dimension under conjugate duality. The other alternative uses an empty bad multiset, semisimple parameters and the exchange of ordered orbital rows of `ExchangeRows`.
* `PrincipalInduction` compares the principal twisted trace on matching tests with the sum of the **ordinary** traces of the full inductions, counted over residual occurrences and divided by the source component index. `PreservesTempered` requires these inductions to be tempered modulo the center for tempered residual classes and general linear blocks of Arthur length one.

Assume `Supported` at \(q\) for each word with identity permutation, including every allowed choice of signs and residual representative. The result is `L.Relations G φ`, multiplicity freeness, temperedness of all target members and `Realizes` for the specified counts at \(q\). The endoscopic identity ranges over all representatives and the local intertwining relation over all presentations. Parameters without such a proper presentation require a separate argument.
