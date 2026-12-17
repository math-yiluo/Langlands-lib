# Geometry of represented lattice comparisons

This module gives the geometric steps used in
[the proof of the lattice transition](LatticeTransitionProof.md). The two
quotient schemes are given. This permits a direct proof of finiteness by
examining the kernel of the comparison.

## Descent of étaleness

For maps $W\xrightarrow{p} X\xrightarrow{g} S$, suppose $p$ and $gp$
are étale and surjective. Surjectivity of $g$ is immediate and
`smoothEtaleSourceDescent` gives smoothness. For unramifiedness, pull the
diagonal of $g$ back along the map $W\times_S W\to X\times_S X$. The
pullback is $W\times_X W\to W\times_S W$. This is an étale monomorphism
by the diagonal comparison in `FiniteEtaleSourceUnramified`, hence an open
immersion. The map used for base change is étale and surjective.
`SchemeFlatPropertyDescent` gives descent of open immersions along this
map, with no quasi-compactness assumption on $p$. Thus $g$ is formally
unramified and smooth, hence étale. `etaleComparison` applies this
argument to a commuting triangle over a base scheme.

## Detecting the kernel

An étale scheme over a field is locally Artinian and thus discrete. Each
singleton is open and has a geometric point by
`FiniteFieldTorsorPoint.nonempty_ringPoint_of_locallyOfFiniteType`.
Two consequences of `coversPoints` are used here.

* A homomorphism from an étale group scheme that kills all geometric
  points is trivial. Its scheme kernel is a closed subgroup because a
  group scheme over a field is separated. The inclusion is surjective
  by geometric point coverage, hence an isomorphism since the source of
  the homomorphism is reduced. In `killsFine` this shows that the coarse
  projection kills the entire fine subgroup scheme.
* An étale scheme with only finitely many geometric points has a finite
  underlying space. It is quasi-compact and locally quasi-finite, hence
  finite over the field by `IsFinite.of_locallyQuasiFinite`.

Write $q=fq'$ for the factorization of the two projections. On geometric
points $q'$ sends $\ker q$ onto $\ker f$, since every point of the latter
lifts through $q'$ and each lift lies in $\ker q$. This surjection factors
through the finite quotient by $\ker q'$, using the given relative index.
Thus the scheme kernel of $f$ has finitely many geometric points by
`kernelPointsEquiv`. It is étale by base change, so it is finite. Finally
`KernelPair.isPullback_scheme` identifies the pullback of $f$ along itself
with projection from the product of its source with its kernel. Finiteness
descends along the surjective étale $f$. This proves `finiteComparison`.

## Comparison of neutral groups

`neutralComparison` restricts an étale quotient $q:G\to Q$ to $G^0$.
The argument uses `ConnectedFieldOpenProduct.surjective` twice. In a
connected locally finite type group over a field the product of any open
neighbourhood of the identity with itself covers the group. An affine
neighbourhood gives a quasi-compact product, proving quasi-compactness of
$G^0$ as in the open product argument of `SmoothFieldComponent`.

The kernel of $G^0\to Q$ is closed in $G^0$ and étale over the field, so
it is finite. By `FiniteEtale.geometricFiberFinite` its geometric points
form a finite group. Their images in $G$ belong to the torsion-free lattice,
so they are trivial. The geometric point argument above now applies to the
kernel inclusion. Thus $G^0\to Q$ is a monomorphism, and being étale it is
an open immersion. It factors through $Q^0$ by connectedness. This factor
is an open immersion as well. Its image contains the identity and is
closed under multiplication. The product argument in $Q^0$ therefore
makes the factor surjective, giving the required isomorphism compatible
with the two inclusions.
