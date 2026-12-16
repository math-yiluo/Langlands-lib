# Descent of the relative scalar sum through an intermediate Levi

`KPLeviClass.Grouping` groups the blocks of a small Levi $M$ into the blocks
of an intermediate Levi $L$. It records the block sizes, a bijection of the
indices, and compatible choices of distinguished indices for normalizing the
scalar tuples. The blocks within group $j$ form a Levi $P_j$ in that factor
of $L$. `component` transports the actual matrices along the size equalities.

Write $R$ for the tuples of $n$th roots of unity on the blocks of $M$ modulo
the diagonal. `rootEquiv` gives

$$
R \simeq \left(\prod_j R(P_j)\right)\times R(L).
$$

The outer tuple $v$ contains the distinguished scalar in each group and the
inner tuples $u$ contain the ratios to those scalars. `combine` reconstructs
$b$ from $(u,v)$. The weight $W$ is the product of `chamberWeight` over the
components. Translation by a diagonal scalar in one group leaves its
semisimple centralizer and unipotent orbit unchanged, so the weight at $bx$
is independent of $v$.

Assume characteristic zero, a primitive $n$th root, Mezo's Assumption 1,
primary blocks and injective directions in the factors. If for each $u$ one
has $\sum_v f(\operatorname{combine}(u,v))=y$, then `weighted_sum` proves

$$
\sum_{b\in R}W(bx)f(b)=W(x^n)y.
$$

After summing over $v$, the remaining identity is `chamberWeight_product_sum`.
The primary block hypothesis and Assumption 1 pass to the components.

`compare_limits` applies this calculation over a finite family of intermediate
Levi groups. The factors and test values may vary along a nontrivial filter.
Assume the outer sums match eventually, and both weighted expansions summed
over the intermediate groups converge, the first for each $b$. Summing the
first limits over $b$ gives the second limit by finite interchange and
uniqueness. No convergence of the terms for individual groups is needed.

This proves the limiting step in Mezo, *Comparisons of general linear groups
and their metaplectic coverings II*, §3, Lemma 3.3, p. 531, for the directional
weights of `KPLeviChamberWeight`. The regular comparison and the limit
formulas for the distributions are hypotheses of that step.
