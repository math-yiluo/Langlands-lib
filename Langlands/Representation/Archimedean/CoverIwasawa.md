# Iwasawa coordinates on finite central covers

`exists_coverIwasawaHomeomorph` lifts the \(ANK\) coordinates of
`IwasawaDecompositionProof` to a finite central cover \(p:E\to G\).
In the split and nilpotent directions it uses the continuous
exponential of `FiniteCoverExponential`. The compact factor is
\(p^{-1}(K)\).

The proof takes the split and nilpotent coordinates of \(p(g)\) and
lifts their exponentials to \(E\). If their product is \(a_g n_g\),
the remaining coordinate is \((a_g n_g)^{-1}g\). This lies in
\(p^{-1}(K)\) by the linear factorization. The formulas for these
coordinates are continuous. Projection and uniqueness of the linear
coordinates show that the coordinate map and multiplication are inverses.

For a minimal parabolic pair the abstract split and nilpotent coordinates
are its split component and its nilradical. The compact-first decomposition
is obtained by inversion. If \(g=k\exp(X)\exp(Y)\), the nilpotent coordinate
of \(g^{-1}\) in split-first order is
\(-\operatorname{Ad}(\exp X)Y\). The lifted exponential respects conjugation,
so this change of coordinates gives a homeomorphism on the cover. Each
nilpotent coordinate exponentiates into `coverN` by its defining generators.

The linear nilradical is an exponential subgroup. To see the same on the
cover, take the product of the linear exponentials of \(tX\) and \(tY\) and
recover its nilpotent coordinate from the inverse linear Iwasawa map.
Exponentiating this coordinate on the cover gives a lift of the product
path. It agrees with the product of the two lifted paths since both start
at the identity. Closure under multiplication and inverse then identifies
`coverN` with the lifted exponential image.
The inverse in `coverNilradicalExpHomeomorph` is the nilpotent coordinate of the
compact-first decomposition, since a lifted exponential has compact coordinate
one and split coordinate zero. Projection agrees with the exponential on the
identity cover in these coordinates, so it is injective on `coverN`.

For a minimal pair the polar logarithm of an element of the Levi centralizer
lies in the split Lie algebra by maximality. For an element of the zero Levi
its split coordinate vanishes, so the polar logarithm is zero and the element
lies in \(K\). Conversely, continuous real characters of the centralizer
take values of square one on its compact part. This gives
`zeroLeviSubgroup_eq_inf_of_minimal`. The preimage of this compact intersection
is compact by properness of the cover.

The lifted split group commutes with the lifted Levi and the lifted Levi
normalizes `coverN`, by equivariance of the lifted exponential. With the
additivity of `coverA`, this yields `coverKANCoordinates_mul` for both
the compact and split coordinates. The projection of the compact coordinate
is the inverse of the linear \(ANK\) compact coordinate of \(p(g)^{-1}\).
The split coordinate on the cover is the negative of the corresponding
linear split coordinate. The inverse linear Iwasawa diffeomorphism gives
smoothness of these coordinates on the base.

The covariance formula for normalized induction determines the value of a
smooth section at \(k\tilde a\tilde n\) from its value at \(k\).
Thus `inducedCompactRestriction_injective_of_minimal` holds at each parameter.

The construction lifts the linear \(ANK\) coordinates of Wallach,
*Real Reductive Groups I* (1988), §2.1.7, pp. 45–46, through the finite
cover. Wallach makes the corresponding covering-group transfer in
Theorem 2.1.8(2), pp. 46–47.
