# The compact ray expansion in the original Weyl indices

Consider a rank-one wall point $b$ for a real root in a theta-stable Cartan.
Let $\Lambda$ be a form on this Cartan whose complex extension has a free
Weyl orbit and real values on normalized coroots. Assume `IsConnectedRealPoints`
and equality of the group with its zero group. If the smooth regular germs
have the indicated central character, `exists_compactRayNumerator` gives
coefficients $c_w$ such that near $(0,0)$ and for $t>0$,
$$
 B(z,t)\theta(b\exp(z+t(E-F)))=
 \sum_w c_w\exp(a_w(z)+i r_w t).
$$
Here $B$ is the chamber denominator of the transformed Cartan, and $a_w,r_w$
are the original wall weight and real normal rate. The conclusion asserts
existence of the coefficients without prescribing their values.

The proof uses the open half of a ball in the common coordinates, mapped
by `compactWallChart`. It is preconnected by convexity before mapping, and
[CartanWallRegularChart](CartanWallRegularChart.md) gives regularity on a
sufficiently small such half-ball. The inverse Cayley equivalence of Weyl
groups preserves injectivity of the orbit map by evaluation on transported
Cartan vectors. `expChartCentralCharacter_parameter` cancels the two center
isomorphisms and uses the parameter character formula with a half-sum shift.
Together with `inverseCayleyForm_character` this gives the central equations
on the transformed Cartan.

Apply [CartanSliceTraceExpansion](CartanSliceTraceExpansion.md), identify the
initial eigenvalues on the nonzero basis vectors, and reindex the sum by the
Weyl equivalence. The actions on tangent and normal vectors in
[InverseCayleySliceWeights](InverseCayleySliceWeights.md) are used at the
inverse index, as required by `cartanSliceWeylRate`. The tangent values are
unchanged and the normal values are multiplied by $i$.
