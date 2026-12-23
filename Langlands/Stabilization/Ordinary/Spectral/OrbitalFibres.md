# Factorization of regular stable rows at a discrete level

`RowFactorization` uses local evaluations in the elimination argument for Arthur, *A stable trace formula III*, §5, Corollary 5.2, pp. 71–73. This module derives its `FactorsOn` condition for `DiscreteDomain.Model.stableRow` from product data for the ordinary lifts. The normalization is `DistributionBasis.RegularNormalization` of `Langlands.Stabilization.Geometric.OrbitalNormalizations`, which implements the common scalar in the conventions of *A stable trace formula I*, §1, (1.4) and (1.6).

## Product hypotheses

Fix a place $v$, a local piece $X$ and local linear forms $\tau_{ij}$, with $j$ in a finite set $J_i$. For the regular stable class $\delta$, `OrbitProduct` requires a bijection from its ordinary orbits to $J_i\times\{0,\ldots,n-1\}$. On the realized product test $p(f)$ the lifted orbital integral at $(j,k)$ must equal $\tau_{ij}(f_v)a_k(f)$.

`OrbitalFibres` allows all lifted integrals of $\delta$ to vanish when $f_v$ is replaced by any member of $X$. Otherwise it requires an `OrbitProduct` as above. In this case the $a_k$ must be unchanged by arbitrary replacement at $v$, and for every alternative $i'$ there must be a regular stable class with an `OrbitProduct` for $i'$ and the same $a_k$. These hypotheses include the orbit enumeration, independence of the local stable label within the piece, and product formulas for the integrals. They are not established by the summation argument.

## From lifts to rows

`lifted_sum` uses the common ratio on the ordinary classes to obtain a unit $b_\delta$ relating the basis row to the sum of lifted integrals. `OrbitProduct.row` reindexes that sum by the bijection and distributes the two finite sums to give

$$b_\delta R_\delta(p(f))=\left(\sum_j\tau_{ij}(f_v)\right)\left(\sum_k a_k(f)\right).$$

For `OrbitalFibres.factors` assume $\tau_{ij}(ex)=\tau_{ij}(x)$ for the piece operator $e$. The remaining factor of the row on substitution is $b_\delta^{-1}\sum_k a_k(f)$. Pairing it with any local sum indexed by $i'$ on $e(f_v)$ gives $b_\delta^{-1} b_{\delta'} R_{\delta'}(p(f))$, which is in the required span. For identically vanishing lifts, invertibility of $b_\delta$ gives vanishing of the basis row directly.
