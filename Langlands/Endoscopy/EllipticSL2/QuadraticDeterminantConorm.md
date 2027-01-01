# Finite comparisons for fixed tests at the rational conorms

Fix a group test $f$, an endoscopic function $g$, the twisted inner form, endoscopic datum and measure data $m$ of `OrbitalAverage.MatchesTranslates`. For each positive split central element $l$, let $P_l,Q_l$ be formal finite sums of mixed tests. The two orbital evaluations concern `translate l f` and `shift B D (m.n l) g`. The same $f,g$ occur throughout.

## Extending a decomposition

At each linked rational conorm and choice of orbital data, `Mixed.LinearOn` requires two independent linear forms on the mixed test sums that give the two orbital evaluations throughout the designated set of translates. `Mixed.ConormsOn` requires the particular forms of `Mixed.Conorms` on that set. These use a common regular mass and the real singular orbital and torus masses related by `CalibratedOrbits`, including the finite coordinates of each mass. Both representations may depend on the linked data.

Let $U$ be a list of $k$ translates satisfying `Mixed.FamilySamples` for $P,Q$. The two lemmas `eq_left` and `eq_right` compare linear forms on just one side by testing their difference against zero on the other side. Consequently `FamilySamples.conorms_iff` characterizes a simultaneous calibrated decomposition by two requirements.

* A calibrated decomposition holds on the range of $U$.
* For every $l$, a linear representation holds on the range of $U$ enlarged by $l$.

Indeed, the calibrated forms from the first condition and the independent forms from the second agree on the selected translates. Their evaluations agree everywhere by the two lemmas, so at $l$ the calibrated forms give the actual orbital evaluations. This proves that one can keep the calibrated masses fixed as $l$ varies. The converse restricts the common decomposition and forgets calibration on the enlarged sets.

`FamilySamples.conorms_iff_finite` gives a symmetric criterion using `ConormsOn` on every finite subset of cardinality at most $k+1$. It suffices to apply that assumption to the image of the list and each enlargement by one element. The number of subsets can be infinite.

## Comparing the two sides

`Determinant.Grid.matchesTranslates` takes the two requirements above and a grid of `QuadraticDeterminantProbes` for the families of mixed tests, with indices in the positive split centre. Each selected cell must have a factored adelic probe with nonzero complementary factor and matching on its specified trace fibre. Only these auxiliary functions may vary by cell. For the local interpolation the theorem assumes an open finite window, a nonempty finite family of real places, nonsplit selected places, finite orbit data for the chosen normalizations, and Haar group measures with the real Borel structure.

First `Grid.agreement_iff` gives regular agreement at every translate. Then `Mixed.Conorms.matchesTranslates` applies the interpolation and calibrated singular expansions to the uniform decomposition above. The conclusion is the actual `OrbitalAverage.MatchesTranslates` for the fixed functions. The proof assumes the representations of the orbital evaluations and the existence of the probes.

`Grid.averagedMatching` applies `OrbitalAverage.averaged` to that conclusion. It retains the hypotheses `OrbitalAverage.Inputs`, connected reductivity, quasi-semisimplicity, split regularity, the elliptic measures, and test function conditions on $f,g$.
