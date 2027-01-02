# A common ambient chamber and the dimension of the derived cover

`Langlands.Stabilization.Descent.descentAmbientPin` proves
`DescentAmbientPinStatement`. Fix a frame $A$ in a quasi-split chart $L$
and a geometric root datum $Q$ on its torus $T$. The proof uses the Borel
$B$ of the frame to choose a chamber. The dimension calculation works in
every chamber.

## Recovering the Borel on the given torus

Over $K=\overline F$, the equality `A.torus` identifies the image of
$T(K)$ with the torus of the preserved pair in coefficient coordinates.
`WeylPoints.mem_range_carrier_iff` converts the first image to the points
of the geometric inclusion. The pair's torus factors through $B$, so
these points lie in $B(K)$. Since $T_K$ is smooth and $B$ is closed,
`SubgroupFunctor.range_le_of_algClosed_points` gives containment on every
test scheme. The inclusion of $T_K$ therefore factors through $B$.

The equality between Galois conjugation and the action on coefficient
points, together with `MW.Splitting.borel_mem`, turns `A.rational` into
stability of $B(K)$ under conjugation by every Galois element. The Borel
is smooth, hence reduced and locally of finite type. Thus
`range_radicalGaloisHom_eq_of_points` gives equality of the transported
and original subgroup functors.

## Stability of the simple roots

By `regularCocharacterBorel` the Borel containing the split maximal torus
$T_K$ has the form $P(\nu)$ for a regular cocharacter of $T_K$.
`IsRootDatumOf.regularCocharacterBase` gives a base of `Q.P` in which
$\alpha$ is positive exactly when $\langle\alpha,\nu\rangle>0$.

For the twist, the action at the unit equals the base change of the chart
automorphism. It preserves $B$ by `A.P.preservesBorel`. The compatibility
`A.T.tbar_twist` of the torus inclusion with this automorphism gives
$P(\theta\nu)=B$. For Galois transport, naturality of cocharacter transport
and `Dynamic.parabolic_transportCocharacter_eq_descentTransport` give
$P(\sigma\nu)=\sigma B=B$.

In either case let $e$ denote the character action and $\xi$ the translated
cocharacter. The action permutes all roots and satisfies
$\langle e\alpha,\xi\rangle=\langle\alpha,\nu\rangle$, so $\xi$ is
regular. By the equality criterion of `regularCocharacterBorel`, $\xi$
and $\nu$ have the same signs on all roots. Applying this at $e\alpha$
shows that $e$ preserves positivity. The simple roots are the
indecomposable positive roots, so `mem_support_equiv_iff_of_isPos` gives
stability of the base support. For the original Galois action, `Q.idx_eq_iff`
identifies the index of `Q.galOrbit σ a` with the Galois translate of the
index of $a$. The inverse identities for `Q.idx` and `Q.orbitOf` then give
stability of the image of the support, as required by `StableBase`.

## The dimension for an arbitrary base

Let $X$ be the triplet and $D$ its twisted inner comparison with $L$.
`Lie.finrank_kernel_eq_of_isogeny` applied to `X.group.π` equates `X.dimSC`
with the Lie dimension of the derived group of `X.group`. The frame's
torus resolution supplies the derived inclusion and simply connected
cover for a `Geometric.Component` with group `L.group`. Converting
`D.groupIso` to a local group isomorphism over the geometric point lets
`Component.derivedDimension_eq_of_localGroupIso` identify the two derived
dimensions.

On this component `derivedLieDimensionCoroot` gives
\[
  X.\mathrm{dimSC}=|Q.J|+\operatorname{rank}_{\mathbb Z}
  \langle Q.P.\mathrm{coroot}(j)\mid j\in Q.J\rangle.
\]
For any base $b$, `b.flip.toWeightBasisInt` is an integral basis of this
coroot span indexed by the support of $b$. The equivalence from `Q.J` to
`A.T.OrbitRoot` given by `Q.orbitOf` also preserves the cardinality of
that support in its image. Both counts therefore use individual absolute
roots, before taking any quotient by the twist.
