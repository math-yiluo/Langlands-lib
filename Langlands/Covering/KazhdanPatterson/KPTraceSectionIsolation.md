# Isolating a tuple in a summable comparison of section traces

`HasKPSectionComparison` compares a source multiset of tuples, indexed by `none`, with a family indexed by `some i`. At every strict integral weight, the sum of the weighted tuple character sums of this family converges to the weighted source value.

`kpTraceSectionIsolation` proves `KPTraceSectionIsolationStatement`. Suppose all multiset cardinalities are bounded by a common natural number and the source multiset is nonempty. Consider two comparisons on the same multisets, with weights $a$ and $q$. Assume each $a(\mathrm{some}\ i)$ is a natural number in $\mathbb C$ and it is nonzero whenever $q(\mathrm{some}\ i)$ is nonzero. Then only finitely many indices have both a nonzero $q$ and a nonempty multiset. The comparison for $q$ remains true when one replaces each character sum by `kpCellProjection` at any prescribed tuple, its multiplicity divided by its Weyl stabilizer order.

## Derivation

Restrict the comparison for $a$ to strict weights with final coordinate zero and take every scaling degree equal to one. `HasKPRegularWeightComparison.clear_spectral_weights` supplies a common nonzero denominator including the source coefficient. Apply `HasKPRegularWeightComparison.finite` and the support hypothesis to obtain the finiteness assertion for $q$.

The union of the contributing multisets has finite support. `exists_kpCellInterpolation` gives one finite combination of strict evaluations agreeing with the desired projection on every such multiset. Terms with zero coefficient or empty multiset give zero on both sides of the interpolation. Apply `hasSum_sum` to the scaled comparisons. The interpolation may use scalar translates of weights, which are included in `HasKPSectionComparison`.
