# Hilbert coinduction for the adelic cover

`KPTraceCoverData.HilbertCoinduction σ` records a unitary Hilbert action with continuous orbits and a continuous linear injection of the continuous coinduction from $P$ with dense range, intertwining the right translations. The structure specifies no choice of a measure or norm formula.

`nonempty_hilbertCoinduction` constructs such a realization when the ambient group is locally compact, Hausdorff, second countable and carries a two-sided Haar measure. It assumes a closed locally compact inducing subgroup $P$, a compact subgroup $U$ with $G=PU$, and the normalization

$$\|\sigma(p)z\|^2=\Delta_P(p)\|z\|^2,$$

where $\Delta_P$ is Mathlib's `modularCharacter`. The factorization gives a compactly supported continuous normalizing weight for the inverse of left Haar measure on $P$. Apply `ContinuousCoinducedHilbertCompletion` to the invariant weighted inner product. Preservation of the inner product gives the isometry property, and joint continuity gives continuity on each orbit. The embedding there is continuous, injective, equivariant and has dense range.

`hilbertCoinduction` chooses a realization on the KP cover using existence with its two-sided `coverHaarMeasure`. Right invariance is supplied by the argument for `coverHaar_right` in `KPSectionCoverMoments`, which descends the question through the open projection with compact kernel to unimodularity of the linear group.

`HilbertCoinduction.unitary` is the resulting type of action in the adelic trace formulas. For any such realization with complete coefficient space, `hasDenseSections` applies `hasDenseSections_of_coind` given `MatchesLocalInduction`. In `central_scalar`, a central element in the inducing subgroup acts on the completion by its inducing scalar. This follows on continuous sections by commuting left and right translation and using covariance, and then on the whole Hilbert space by density.
