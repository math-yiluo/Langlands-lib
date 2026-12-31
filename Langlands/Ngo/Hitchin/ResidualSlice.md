# Étale slices for the residual product

In Proposition 4.15.1 of *Le lemme fondamental pour les algèbres de Lie*,
pp. 85–86, Ngô divides first by local lattices and then by the remaining
local groups, using the global Picard quotient by the affine part. This
module gives sufficient conditions for the Deligne–Mumford step in a
presentation with changes of frame. It does not construct the quotients
of group schemes needed to check those conditions in a given example.

Write $Y$ for the local space, $E$ for the commutative framed group and
$K=D\times M$ for the residual local group times the group of frames.
The action on $E$ is by translation through the shift $s:K\to E$ given by
marking divided by gluing. For any $i:U\to E$, `productSlice` uses the
family $Y\times U\to Y\times E$. Its orbit map factors as

$$
 ((y,u),k)\longmapsto (k_1\cdot y,(u,k))
 \longmapsto (k_1\cdot y,i(u)s(k)).
$$

The first map `sliceChange` is an isomorphism by the inverse action.
The second is the base change of the orbit map on $E$ (`slice_factor`).
Thus singularities of $Y$ cause no additional transversality condition.

Assume that $D,M$ are smooth affine and $Y,E$ separated over the base.
If $(u,k)\mapsto i(u)s(k)$ is étale surjective,
`deligneMumford_of_orbit` applies the restricted quotient chart criterion
of `QuotientSlice` to prove that $[Y\times E/K]$ is Deligne–Mumford.
In particular `deligneMumford_of_kernel` suffices when a smooth surjective
group homomorphism $f:E\to H$ is given and $s$ factors through an étale
surjection $K\to\ker f$. Indeed the étale local sections of $f$ then give
the family by `Framing.exists_orbitMap_cover`.

Independently, with $D,M$ smooth affine and $Y,E$ locally of finite type,
`locallyOfFiniteType` proves local finite type of the quotient stack
by using the full product chart.
