# Recovering the ambient index from finite local data

`finiteSelection` proves `FiniteSelectionStatement`. The ambient index `P.sourceIndex` is the index `ECR.Kind.index` of the kind of the component, which is one or two. It is therefore nonzero, and `scale P.sourceIndex P.sourceIndex`, the product $q^{-1}q$ of the ambient index with the inverse of the same count, equals one. The source selection with total count $q$ is then proved separately on the two alternatives of `FiniteLocal.Selection`.

## Covering parabolic

Fix the cover data, the series `S` of connected Levi labels, the assignment `pick` of labels to fixed classes, the paired equivalences and the orbit data.

* **Resolution.** Apply `leviResolution` to the decomposition `FiniteLocal.Cover.decomposition` of `FiniteCoverProof`, indexed by the fixed classes. It gives a resolution `D` of the induced representation, the count of each fixed class as the number of restricted summands carrying its tag, and the criterion that a class occurs exactly when some summand carries its tag. The detection data of `SourceSelection` retains this resolution `D`, so these exact counts are available.
* **Generic class.** The generic constituent of `Cover.generic` is fixed, and its class occurs because the labelling of the series is onto and the tag of a fixed label is that label. As in `coverResult`, the heredity equivalences transport the one-dimensional Whittaker space and the uniqueness of the generic constituent to the induced representations. The inverse law and the equivalence `smoothInducedEquiv` on sections show that the paired map is surjective.
* **Regrouping.** The private lemma `regroup` interchanges the sums. For each label $z$, the total count of the fixed classes assigned to $z$ equals the number of restricted summands whose tag is sent to $z$ by `pick`. A summand without a tag contributes nothing.
* **Orbit count.** The private lemma `orbit_total` evaluates this number. Restriction of the admissible packet members to the open connected Levi subgroup stays admissible (`Renard.CompactRepresentation.isAdmissible_restrict_openSubgroup`), and the open subgroup is locally compact. `leviOrbitCount`, applied to the given `ConnectedLevi.OrbitFibre` data for the set of labels whose tag is sent to $z$, shows that the number is $q$.

The selection of `SourceSelection` uses `pick` and the given paired equivalences, which allow the conjugate action.

## Contained parabolic

Build the two-coset data of `SourceSelection` from `FiniteLocal.Inside`. Its operators are the connected operators `Inside.connectedOperator`, and `Inside.onSections` gives their formula on sections. As in `insideResult`, heredity identifies the unique generic occurrence and its one-dimensional Whittaker space. The inverse law shows that the self map of the generic operator is surjective (the private lemma `onto_self`). Each occurrence carries the count $q$ in `SourceSelection`. Since `pick` is a bijection between the residual occurrences and the labels, exactly one occurrence is sent to each label, and the total count is $q$.
