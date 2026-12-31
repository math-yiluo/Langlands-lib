# Traces of products with covered Hecke insertions

`IsUniformOutside.HasWordTests` specifies the full central averages of a family of compact tests indexed by words outside a finite set $V$. All words have the central character and central measure of the empty word. Pulling back along the cover map and $q$ gives the local product `insertWord` applied to the base factors $F$. This is an internal condition connecting `KPLeviCutWord` with the induced traces of `KPLeviInducedTrace` and `KPLeviDiffuseTrace`. The family obtained by translating a single central test satisfies it when its full average has product $F$.

Let $q$ be continuous and surjective onto the group of the tests, with the topological and measure assumptions in `HasWordTests.action`, including a discrete subgroup, a two-sided Haar measure on the group and a central Haar measure. In one adelic unitary action, suppose $T_0$ and $T_l$ realize the cuts of the empty word and $l$, respectively, in the sense of `HasCutAction`. Then

$$T_l=Y_{l_1}\cdots Y_{l_m}T_0,$$

where $Y$ denotes `uniformLetters`. Indeed `HasKPTestProduct.unique` identifies the full average for $l$ with the one obtained by translating the empty representative. The unchanged central data allow `HasCutAction.of_full_eq` to transfer the cut action to this translate. Uniqueness of the operator and `HasCutAction.translateWord` give the formula.

Both trace results assume `HasOutsideUnits` for the base pair of factors, Mezo's first assumption and rank greater than one. The empty operator then has outside-fixed image by `HasCutAction.fixed`.

* `HasWordTests.leviTerm` assumes a dense realization of sections of a proper discrete Levi summand, compactness of the additive adele quotient and the indicated continuous identifications of completions. If the empty cut is trace class and every word has a cut operator, then $l\mapsto\operatorname{tr}(B T_l)$ is a `KPLeviTraceTerm` for `KPGenuineBlockSystem`, for any fixed bounded $B$. The operator formula identifies this function with the intertwined trace in `HasDenseSections.leviTerm`.
* `HasWordTests.diffuse` treats a countable series of families over real normed spaces with additive Haar measures. It assumes interval twists at each outside place, almost everywhere dense section realizations and cut actions, almost everywhere trace class of $B T_0$, integrability of its trace and summability of the integrals of the absolute traces. The sum of integrals of $\operatorname{tr}(B T_l)$ has a `KPDiffuseWordExpansion` at any chosen outside place. For each integral it suffices to intersect the two full-measure sets for $l$ and the empty word, then substitute the operator formula. `IsUniformOutside.diffuse` applies to the resulting series of intertwined traces.

These statements classify the contributions of the given families. The existence of a global spectral decomposition into such families and its analytic hypotheses are separate questions.
