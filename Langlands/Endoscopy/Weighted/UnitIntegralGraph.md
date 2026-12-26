# The graph of the unit value from moving orbital integrals

The sum over intermediate Levis in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, II.1.5, pp. 194–196, gives the
singular value by a limit. The following construction derives a linear
functional from `unitDeformation` and the comparison with one modified
integral in `unitIntegralComparison`. The proof of convergence used there
is based on Arthur, *The local behaviour of weighted orbital integrals*,
§5 (5.5)–(5.7), pp. 248–249, and §6 (6.1)–(6.5), pp. 250–254. The graph
construction is internal.

## Integral pairs

Fix a finite list of coefficient functions $k_i$ on the split torus and a
finite set $S$ of characters defining general position. In `unitIntegralPairs`
the first coordinate $J$ has the witnesses of `unitTerms`. In particular,
there is one `UnitDeformation` with a bijection of its Levi spaces with the
index set. The coefficients $k_i$ and the values $J_i$ agree near one in
general position with its basis sums and its twisted unit integrals. The
integrability and outer descent hypotheses of `unitTerms` are retained.
The second coordinate $u$ is the general position `limUnder` at one of
the single modified integral `P.integral M.ν` from these same witnesses.
This uses the same discriminant factor, character, test and fixed quotient
measure as the deformation. Projection to $J$ gives exactly `unitTerms`.

## Convergence and linearity

Suppose $F$ is a characteristic zero nonarchimedean local field and
`SeparatesConstants F S` holds. For a pair as above the sum

$$f_J(a)=\sum_i k_i(a)J_i(a)$$

converges in general position by `unitDeformation`. Intersecting finitely
many neighborhoods, reindexing by the Levi spaces and applying
`unitIntegralComparison` gives eventual equality with the single integral.
The general position filter is nontrivial by `nhdsWithin_positions_neBot`.
Consequently the scalar $u$ is the actual limit of $f_J$.

`tendsto_unitIntegralPairs` extends convergence to the complex span of the
pairs by addition and scalar multiplication with $k$ fixed. This argument
takes the limit of the combined sum and requires no limits for its individual
terms. Projection commutes with taking spans. Hence each $J$ in the span of
`unitTerms` has a lift and the second coordinate of every lift is its unique
limit. This is `mem_span_unitIntegralPairs_iff`. The resulting linear map
`unitValue` is defined by the limit, with linearity deduced from the graph.
Identifying a given distributional weighted form on an orbit with the
single modified integral still requires a pointwise formula for that form.
