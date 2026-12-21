# Finiteness at fixed tests in an integral sector comparison

`HasKPFiniteTestLists` fixes tests $u,y$ at two places $a,b$. For any finite lists of covered tests at the other places, the indices with nonzero traces on $u$ and $y$ and on at least one test in each remaining list must form a finite set. The lists can contain arbitrary Schwartz–Bruhat functions.

`KPTraceCoverData.HasIntegralSectorComparison.finiteTestLists` retains the data and identity of an integral sector comparison and adds `HasKPFiniteTestLists` for the indices $\sum_{j:J}\operatorname{Fin}(d_j)$, so the finiteness counts the individual copies. Here $J$ embeds in the given family of subspaces, $d_j$ are the comparison multiplicities, and the indexed subspaces have the prescribed central action and lift outside the selected set.

The two distinct auxiliary places belong to the selected set. At $a$ use the covered member of a comparison pair whose average for the restricted character is an inverse coefficient of an admissible irreducible representation. At $b$ use the translated subgroup indicator of an elliptic period. At every selected place other than $a$, assume `HasKPPowerComparisonTests` for the same measures and characters as the comparison. The theorem also takes the local topological and Haar measure hypotheses used in the trace results, including right invariance at $a$.

## Proof

For every indexed subspace the local action of the centre is the restriction of the same adelic character by `HasKPCentralAction.finite_scalar` applied to the irreducible isotypic models. Thus the covered traces at $a$ have a gap at zero by `HasKPTraceGap.of_inverseCoefficient`, while `HasKPPowerComparisonTests.weightedFiniteness` applies at $b$. A comparison pair at $b$ exists by taking the zero test. At each other selected place the finite list has a single trace majorant by `HasKPPowerComparisonTests.majorant`.

Every tuple of comparison pairs gives a summable product with a common nonzero scalar by the original identity. `HasKPWeightedFiniteness.product` now gives the asserted finiteness. The majorant argument uses only the comparison pairs in this identity and allows the tests in the given lists to vary independently of any matching requirement. The conclusion does not give one finite set valid as the lists vary.
