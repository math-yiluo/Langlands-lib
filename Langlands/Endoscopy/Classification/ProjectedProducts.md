# Recovering a comparison on arbitrary distinguished tests

`ProjectedComparison` gives sufficient identities for the full quotient sum in `DiscreteProducts`. It is derived by combining `ComponentAverages` and `ComponentEvaluation`. Write $G$ for the full quotient, $H$ for the connected subgroup, $d$ for the global orbit count and

$$
V_a(f)=\frac{d}{|H|}\sum_{y\in a+H}g_y(f)c_y.
$$

Here $g_y$ is a distinguished GL evaluation, $c_y$ is independent of the distinguished test, and $R(f)$ is a proposed spectral value. Outside the even orthogonal case the input is $V_0(f)=R(f)$ on all tests. For an even orthogonal group let $f_0,f_1$ denote the two test restrictions. There are two cases.

* With an odd-degree block, require $V_0(f_0)=2R(f_0)$ and $V_a(f_1)=2R(f_1)$ for the generator $a$ of some odd-degree block, which can depend on the outer test.
* With all blocks even, require $V_0(f_0)=R(f_0)$ and $R(f_1)=0$.

`componentFactor` records the multiplier in the connected comparison. `full_of_projected` assumes additivity of $R$ across the two components, matching of blocks and degrees, GL presentations, the zero trace rows, the principal kernel property and ECR1 in strictly smaller degrees. Applying `coset_part` to zero and, when needed, to the vector of an odd block replaces each projected GL sum by the same sum on $f$. Substitution gives `Late.Completes`, so `Late.completes_iff` yields

$$
d\sum_{y\in G}g_y(f)c_y=|G|R(f).
$$

`ProductData` uses the signs, auxiliary family, supplementary packets and finite rows of `OrdinaryProducts`. It requires one action on all rows as in `SupplementaryReflection` when the group is even orthogonal and all global blocks have even degree. For each auxiliary test and supplementary test, `coefficient` collects the shifted sign and auxiliary value with the unshifted supplementary product. `spectral` sums weighted ordinary traces, retaining each occurrence. `spectral_split` applies `partTest_trace` term by term. `ordinary` takes the projected comparisons for these coefficients and traces as input, applies the full sum identity, and obtains the required reflection on each selection from `flip_of_outer`. This reduction does not construct the row family or prove either projected spectral comparison.
