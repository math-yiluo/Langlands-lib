# Regular unitary contributions at a split place

Let $q$ be a rational finite place and $v$ one of the places of $E$ above $q$,
selected in an enumeration of these places. Suppose $v$ splits in $F$ and $p$
above $v$ has a central simple algebra chart $F_p\otimes_F A\simeq\Delta$.
`splitUnitaryProjection` maps the rational local unitary group at $q$ to
$\Delta^\times$ by taking the factor at $v$, using the inverse of the split
graph isomorphism and applying the chart at $p$.

`isRegular_of_splitUnitarySupport` assumes an adelic factorization of the unitary
test retaining $q$ and regular projected support of its factor there. Every
rational norm-one point contributing to the unitary trace then has regular
coordinates in $A^\times$.

For a division chart, `SplitDivisionExceptionalTests.regularSupport_pair` gives this conclusion and
regular twisted norm support of the division test. The division factors at $p$
and its conjugate are the two exceptional tests in the chart, with the local
involution on the conjugate factor. The unitary factor at $q$ must equal their
convolution on the projection times an arbitrary function on the local group.

## Origin and proof

The projection combines `placeFactorsUnitaryEquiv` and `splitUnitaryFactorEquiv`.
The adelic inclusion sends a principal point to its rational division point.
The local decomposition and the graph description then identify the projection
with localization of that point, by `splitFactorPoint_chart_val`.

By `canonicalNormOneAverage_unitary`, a nonzero average at a conjugate implies
nonvanishing of the test there. Factoring off the $q$ component gives regularity
of the projection of that conjugate. Conjugating back and using the localization
identity give regularity at $p$, which descends by separability of the reduced
characteristic polynomial. For the pair, nonvanishing of the product forces
nonvanishing of its specified factors. Apply `SplitDivisionExceptionalTests`'s
regular support property on the unitary side and its twisted norm support lemma
from `HarrisClozelPlaceChartRegularity` on the division side.
