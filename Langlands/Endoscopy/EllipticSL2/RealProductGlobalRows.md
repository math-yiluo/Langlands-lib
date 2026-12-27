# Interpolating with a common rational point

Use the number field, nonsquare $d$, nonempty finite selection of real elliptic places, and finite set $S$ of finite places as in `RealProductWeakApproximation`. Fix an open set $W$ of finite coordinate tuples. `Row d W` consists of regular global norm-one points $u$ whose coordinates at $S$ lie in $W$. Write $u_\infty$ and $u_S$ for `realPart` and `finitePart`.

Let $E(y,u)$ be a complex factor indexed by tests $y$ of any type. `FiniteContinuous E` means that for every $y,u$, as $v_S$ tends to $u_S$ through the allowed rows, $E(y,v)$ tends to $E(y,u)$. An ambient function continuous at each of these tuples gives such a family by `finiteContinuous_of_continuous`.

For distinct real torus tuples $z_j$ in a finite family and arbitrary complex coefficients $c_j(y)$, `interpolation_iff` characterizes when the rows

$$E(y,u)\prod_i g_i(u_{\infty,i})$$

interpolate the values

$$\sum_j c_j(y)\prod_i g_i(z_{j,i}).$$

The condition is that each function $y\mapsto c_j(y)$ be interpolated by the rows $E(y,u)$. Here `Interpolates` requires a single finitely supported linear combination working exactly on any prescribed finite list of tests, with coefficients allowed to depend on the list.

## Argument

For fixed $u$ and arbitrary real tuple $z$, `joint_neBot` uses `dense_globalSamples` to approach $(z,u_S)$ with $(v_\infty,v_S)$. The finite components of $u$ are regular since the maps into the completions are injective. Intersecting a neighbourhood of $u_S$ with $W$ keeps the approximating points admissible. Continuity and `Interpolates.of_tendsto` give `interpolate_at` with value $E(y,u)\prod_i g_i(z_i)$. In `interpolate_factor`, first interpolate the desired coefficient on the finite list of $y$'s. Substitute the preceding expansions for each row in this finite combination. Summing over $j$ proves sufficiency.

For necessity, `coefficient` uses `product_bump` to choose $g$ with value one at $z_j$ and zero at the other tuples. Absorb its value at each sampled real tuple into that row's coefficient. This direction uses neither continuity of $E$ nor openness of $W$.

`paired_products_iff` includes source tests $f$ whose regular rows agree with evaluations of a fixed transfer $T(f)$. It requires the same $E$ on both sides. Equality of the two rows forces the proposed source value to be the displayed distribution at $g=T(f)$. Conversely that identity and interpolation of every coefficient suffice, by precomposition of the target formula.
