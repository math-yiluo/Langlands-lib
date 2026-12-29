# Geometric root coordinates under a corrected Galois action

This is the root subgroup calculation for the exceptional pair of
Halleck-Dubé, Lemma 16.21, pp. 159–160. It lifts the character identity
of `PairDefectAction` to an identity on points of the additive root
subgroups over the separable closure $\Omega$.

`RootCoordinate` consists of a torus-equivariant map from the additive
group of a field to the pinned group, of specified root weight, with
nonzero tangent at zero. The upper and lower coordinates of
`RootBinaryTransport` give examples. For the lower coordinate one uses
$[[e,f],e]=2e$ and $e\ne0$ to deduce $f\ne0$ when $2$ is nonzero.

The derivative of any equivariant map of the same weight is a multiple
of the chosen tangent because the root space has dimension one. Scaling
the chosen parameter by this multiple gives an equivariant map with the
same derivative. The uniqueness theorem `eq_of_isTorusEquivariant'` in
`KostantLiftGalois` identifies the two maps. In the presence of a regular
Cartan element, the point map of a root coordinate is injective. Its
action by inverse conjugation displaces that element by the parameter
times a nonzero root value times the tangent.

Fix $\sigma$ and a normalizing point $n$ inducing the same torus
isomorphism as the diagonalization defect. If the corrected root
permutation sends $i$ to $j$, apply the scaling argument to the
Galois conjugate of a coordinate $X$ at $i$, conjugated further by $n$.
By `root_weight` this map has weight $j$. For a coordinate $Y$ there,
`DefectAction.transport_unit` uses a regular Cartan element to obtain
$$
n\,\sigma(X(s))\,n^{-1}=Y(c\,\sigma(s))\qquad(s\in\Omega)
$$
with $c\in\Omega^\times$. Indeed, $c=0$ would identify the images of
$0$ and $1$ under $X$. This result concerns a nonzero field scalar
and makes no assertion on its valuation.
