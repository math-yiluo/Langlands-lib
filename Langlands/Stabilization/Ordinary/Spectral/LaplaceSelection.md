# One multiplier for the discrete trace across radii

This is a derived form of the discrete selection step of Arthur, *A stable trace formula III*, §4, pp. 44 and 49–50. It combines `HermitianStrip` and `InfinitesimalSlice` for an ordinary discrete system.

A `Representatives` assigns each common parameter $\omega$ a complex-valued real-linear functional $z_\omega$ on the real test space. Negative complex conjugation must stay in the orbit for the isometric action $\rho$ of $W$, and distinct labels must have distinct orbits. The first property allows `point` to put a representative with the required real-part bound in the Hermitian strip. `eq_of_orbit` uses the second property to identify labels from equality of orbits there.

Fix an ambient tuple $f$ at a single level $L$ and the component character maps $c$. Suppose the target $\omega$ and all nonzero initial slices at all radii have real parts bounded by $r$. Assume that each invariant smooth multiplier supported in a ball of positive radius admits archimedean operators satisfying `ScalarLaw` with its Fourier–Laplace values at the chosen representatives, simultaneously at all radii. Then `exists_selection` yields one multiplier $a$ of finite positive support bound and one such family $P$ of operators, with
$$
\lim_{n\to\infty}\operatorname{discreteAt}(D,L,t,\operatorname{transform}_L(P,n)f)
=\operatorname{slice}(c,L,t,\operatorname{input}_L(f),\omega)
$$
for each $t$ at which the sequence satisfies the translate estimates. Indeed `HermitianStrip.peak` supplies $a$ with transform equal to one at the target and bounded by one on the whole strip. At every other label having a nonzero initial contribution the bound is strict, so `slice_limit` applies.

`finite_radii_limit` sums the limits over any fixed finite set containing the target radius. When the common radius function agrees with the component radii, `slice_eq_zero_of_radius` kills every term except the target radius. No interchange of limits and infinite sums over radii is used.

`discreteAt_eq_of_power` also allows a separate realization of a multiplier power. If the second scalar equals the $n$th power of the first at every class in the support, `slice_transform` gives equal values in each slice. Summation gives equal discrete trace values under the indicated estimates on the initial test and both transformed tests.
