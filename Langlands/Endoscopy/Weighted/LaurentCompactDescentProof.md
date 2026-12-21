# Comparing the two sums by transfer at the common indices

## The regular identity at one index

`LieEvaluation.PresentsLocal.value_eq` applies `LieEvaluation.value_eq` to
the given relation on the two subtraction towers. Its conclusion identifies
the covered evaluation with the stable value of the local family.

At one common index `CompactLieData.LaurentAt.regular` uses
`pairedLaurentTransfer` with the two local families, the invariant Levi
directions, unramifiedness and the model inputs on both diagrams. The two
based data lie in the same universes, so the same assumed
`WeightedFacetIndependenceStatement` applies to both. The proof also uses
`OrdinaryKernelStatement` and `ToralIntegralStatement`. The new target
correspondence and the one specified by the covered pair agree. Indeed,
the new graph consists of pairs with compatible reduction measures, so
`PairedAt.graph` applied to the specified toral transport identifies their
second parameters. Consequently `PairedMatching` gives preservation of
integrality for the specified map.

Frame invariance and the assumed integral identity on the chosen Laurent
series diagrams give the equation at every integral argument with the
original paired measures. Outside this locus the two stable values
vanish by `StableLieFamily.stable_zero`. Apply
`PairedRegularIdentity.iff_integral` and then the two presentations.

## Projection and summation

`laurentCompactDescent` bounds each individual prime exclusion by the
finite supremum, retaining the common bound on the group order. The
preceding argument gives `P.nonstandard`. Apply `descentProjection` via
`P.projected` to compare the two terms at each index with the covered
values. The barred term $s_I$ is the **second** value at $b_2$ and
the epsilon term $s_J$ is the **first** at $b_1$. The comparison
`inducedPairs` gives $j(b_1)=b_2$ and realizing center diagrams with
$c_J\ne 0$ and the corrected ratio

$$\frac{c_I}{c_J}=[S_1:S_2]^{-1}=\rho.\mathrm{coefficient}(M).$$

Thus the regular identity $s_J=\rho.\mathrm{coefficient}(M)s_I$
gives $c_I s_I=c_J s_J$. The same comparison sums the weighted equalities
over the common set. Only the last implication needs `P.standard`, the
ordinary Lie identity on each barred row with nonzero determinant.
`P.ordinary_eq` identifies the ordinary expression with the barred sum,
and `EpsilonValues.sum_eq` writes the epsilon sum as the endoscopic
regular sum.
