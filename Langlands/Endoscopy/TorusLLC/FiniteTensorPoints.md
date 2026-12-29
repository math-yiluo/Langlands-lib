# Rational points from invariant tensors

For a commutative group scheme $T$ over a field $F$ split as a torus by
$K/F$, let $D$ be the cocharacter lattice of $T_K$ and take
$U=K^\times\otimes D$ over the lifted integers. `tensors` equips this
coefficient module with the diagonal action of $\operatorname{Aut}_F(K)$
used by the [section formula](../../GroupTheory/SectionCocycleForms.md).

`Points` is the group of actual $K$-points of $T$ viewed over $F$.
`tensorEquiv` uses [coefficient evaluation](../../GroupScheme/Torus/PointsTensorGalois.md)
to identify $U$ with the additive copy of this group. The intertwining law
of `tensorPointIso` gives `tensorEquiv_action` for the Galois action on points.

Now suppose $K/F$ finite Galois with group $G$ and $T$ affine.
`fixedPoint` evaluates an invariant tensor and descends the resulting point
by [Galois descent](../../GroupScheme/GaloisPointDescent.md).
`extend_fixedPoint` recovers the evaluation upon extension back to $K$.
Injectivity follows by this identity and injectivity of `tensorEquiv`.
For surjectivity, extend a rational point and invert `tensorEquiv`. The
result is invariant by equivariance and injectivity. `fixedPointEquiv`
packages this as $U^G\simeq T(F)$, writing the right side additively.

Finally `fixedPoint_norm` identifies the tensor norm with the
[point norm](../../GroupScheme/GaloisPointNorm.md). After extension to $K$,
the tensor sum evaluates to the product of conjugate points by equivariance.
