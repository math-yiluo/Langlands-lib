# Replacing a local factor of a stable orbital row

The application is the unstable test space in Arthur, *A stable trace
formula III*, §5, Corollary 5.2(b) and its proof on pp. 71–73. This is
an internal sufficient criterion for the `FactorsOn` step of the product
argument. It uses the geometric stable sums and the joint test calculation
of `SourceJointRows`.

`ProjectionLifts.Family` assigns a full test and a joint factorization to
each tuple of inputs. `AtSlot` requires the test at one finite place $w$
to depend on the input at $v$ by a specified map $m$. Replacing that input
leaves every other finite factor and the joint infinite function unchanged.

For a local window $X$, cut $e$ and set of linear forms $\sigma$,
`Separates` asks for the following local comparisons. For each global
regular stable class $\delta$, the orbital sum at its projection to $w$,
evaluated through $m$, either vanishes on $X$ or equals $b\tau$ there
for some $\tau\in\sigma$. In the second case, for each $\varphi\in\sigma$
there must be a replacement projection at $w$ compatible with the height
equation and with local sum $c\varphi\circ e$ on the entire input space,
where $c\ne0$. This includes a geometric condition on the projections.

`Separates.factors` assumes each global row on products is a nonzero
scalar $r_\delta$ times the joint value. Split off $w$ and denote the
remaining factor by $A_\delta(f)$. For a change of the input at $v$ to
$y\in X$ the active row gives $\tau(y)r_\delta b A_\delta(f)$.
By `RegularOrbit.joint_surjective` the replacement projection and the
unchanged projections come from a global class $\varepsilon$, since the
set of places contains all infinite places. Its complementary factor is
again $A_\delta(f)$ by `complementary_eq`. Thus
$\varphi(e(f_v))r_\delta b A_\delta(f)$ is the row of $\varepsilon$
multiplied by $r_\delta b/(r_\varepsilon c)$, hence belongs to the
required row span as a function of the tuple.

`factors_regular` obtains these scalars for the regular stable sums
composed with a linear realization into the geometric tests. It uses
`regular_value` with a regular normalization and a Haar family satisfying
`OnLifts`, and equality of the realization of each product with the
height restriction of its full test. The local comparisons and existence
of the specified test family are hypotheses.
