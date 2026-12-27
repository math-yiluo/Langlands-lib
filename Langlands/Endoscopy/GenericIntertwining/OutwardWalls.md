# Testing one orientation of each adjacent wall

This is a sufficient criterion for the nonarchimedean line in `RegularFrame`
at the base field. It concerns the normalization of AGIKMS v3, §1.7 and
Theorem 1.8.1. The length-additive step follows the pattern of §2.3.
The separate opposite product and adjunction tests are motivated by
Arthur (2013), §2.3, pp. 82–83, (2.3.8)–(2.3.10) under the induction
hypotheses of Proposition 2.3.1.

Orient a neighboring pair $Q,R$ away from the source $D$ by requiring
$d(D,R)=d(D,Q)+1$. The chamber distance axioms give one such orientation
for every adjacent pair. `OutwardTests` retains the signed chamber data
and `GalleryProducts`, including the diagonal and both length-additive
identities on dense open sets.

## One coefficient

For each outward pair take a dense open set where $I_Q$ is admissible
and irreducible and $I_R$ is irreducible. Write $A=J_{R|Q}$,
$B=J_{Q|R}$ and $c$ for the product `wallProduct` of the paired factors.
At each parameter in that set require just one section $f$ and one
linear form $u$ such that
$$
u(f)\ne 0,\qquad u(BAf)=c\,u(f).
$$
The section and linear form may depend on the parameter.
`compositions_of_coefficient` uses admissible Schur on $BA$ to obtain
its scalar and cancels $u(f)$ to identify that scalar with $c$. When
$A$ is surjective, evaluating $AB$ on $Av$ gives $cAv$. Irreducibility
of the target leaves only the additional case $A=0$, in which $c=0$.
The paired products in the two directions agree since `paired_product`
expresses each as the product of the same two normalizers in opposite
order. This argument works even at a zero of a scalar.

## Positive weights and reflected adjunction

For each positive weight of the source, require a centered decomposition
of its pair and an identification of the negative pair with its dual.
`ReflectedPair.of_centered` gives the two reflected scalar comparisons.
If a separating weight is absent from the source, its negative occurs
there by `opposite_of_signed`. Applying the comparisons at the conjugate
argument reverses them. This proves the scalar part of `toWallTests`.

`OutwardTests.toReflectedLine` takes the real direction, height data,
meromorphic family and injective inner product realizations of
`WallTests.toReflectedLine`. It requires adjunction on an accumulating
set only in the outward direction. The involution $z\mapsto-\bar z$
transports the punctured neighborhood to the reflected one. Hermitian
symmetry with exchanged arguments gives the reverse pairing there.
The resulting `ReflectedLine` supplies the existing normalized value
and Whittaker specializations subject to their remaining hypotheses.
This criterion leaves the outward coefficient and adjunction identities,
generic representation hypotheses, and the centered models as inputs.
