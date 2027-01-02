# Whittaker distributions on the locus of nonzero intersections

`BruhatDistributionVanishing` is an intermediate vanishing criterion for the boundary argument in `MinimalWhittakerBruhat`. It concerns a complex distribution on the open set of units of the ambient real algebra. Both parabolics are minimal and the generic cell supplies a unitary character on the conjugate by the long element of the first nilradical subgroup.

Write $w$ for the long representative. In coordinates before left translation by $w$, the distribution takes the test $x\mapsto a(m^{-1}x)$ to $\chi(wmw^{-1})T(a)$ for $m$ in the first nilradical subgroup. On the right it is invariant under multiplication of the argument by the second nilradical subgroup. Group elements in these test formulas act through the given embedding into the units.

Suppose every support point in the units comes from a group element $g$ such that
\[
\mathfrak n_B\cap\operatorname{Ad}(g)\mathfrak n_P\ne 0.
\]
The conclusion is $T=0$. The condition is designed to produce, via `GenericStabilizer`, the infinitesimal relation with nonreal eigenvalue required in `LinearFieldDistributionVanishing`.
