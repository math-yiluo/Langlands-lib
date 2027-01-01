# The rational fibre at the identity of $\mathrm{SU}(3,1)$

`unitaryRationalFibre` proves `UnitaryRationalFibreStatement` using the equality of
geometric images `Chart.geomStable_eq_full` from
[UnitaryCentralizerProof](UnitaryCentralizerProof.md). The calculation specializes
the change of base point and count in C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.8.4, pp. 920–921,
(4)–(6) (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
We work at the rational identity in the original chart of
[UnitaryCentralizer](UnitaryCentralizer.md).

## The inclusion and the return condition

Write $\Gamma=\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ and use
$I,Z,G$ for the geometric points of the stable centralizer, the full
centralizer and the ambient group, respectively. Take `D.j` to be the map
on geometric points of `stableι`. It is injective because the inclusion is
closed (`stableCentralizer` and `EllipticTransport.closed_inj`). It commutes
with Galois action by functoriality. Affineness and smoothness of the ambient
group give locally constant Galois orbits by
`GaloisPoint.conjugate_isLocallyConstant`. Thus `D.Y` is precisely the set of
stable transporters, given by $y\sigma(y)^{-1}\in I$ for every $\sigma$.

The geometric images of $I$ and $Z$ agree. For any inclusion with this full
image, `Chart.returns_iff_doubleClass` identifies the rational return
condition with membership in the double class of $1$. Indeed, let
$E(y)=y^{-1}\theta(y)$ be the endpoint. If $E(y)$ is the geometric point of
the rational twisted conjugate by $r$, then $E(y)=E(g)$ for the geometric
point $g$ of $r$ by `EllipticClasses.geo_conj`. Composing each transporter
with $g^{-1}$ using `endpoint_mul` gives $E(yg^{-1})=E(1)$. By
`mem_full_iff`, $yg^{-1}$ belongs to $Z$. Since $g$ is fixed, this gives
$y\in I\,1\,G^\Gamma$. Conversely, write $y=z\,1\,g$ with $z\in I=Z$
and $g\in G^\Gamma$. The point $g$ descends to a rational point by
`EllipticClasses.descend`. Since $E(z)=1$, composition gives $E(y)=E(g)$,
the required rational conjugate.

## The two counts

For `B.i` take the map from the geometric points of the full centralizer.
The inverse image of `D.j.range` is all of $Z$, so the unique map to the
one-element group is an equivariant surjection with the required kernel.
Both its fixed component group and the image of its rational points have
order one. Applying the two cardinal identities in the assumed
[DescentComponentsStatement](DescentComponents.md) gives first rational
index one and then fibre cardinality one. The identity of $Z$ and the
identity right factor exhibit the base class in that fibre, so
`trivial_components` identifies the fibre itself with the singleton.

Finally, if a finite selection covers the base double class, choose a
representative over it. It returns by the equivalence above. Every other
returning element of the selection has the same double class and hence is
the same representative by injectivity on the selection. This proves
multiplicity one over the rational identity class. It leaves the other
rational classes in the stable orbit and the Weyl group comparison in (7)
outside the count.
