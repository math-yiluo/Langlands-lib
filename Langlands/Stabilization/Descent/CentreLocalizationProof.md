# Proof of the comparison of localization kernels

`centreLocalization` proves [CentreLocalizationStatement](CentreLocalization.md).
It follows the permutation lattice argument of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.6.1,
printed p. 705, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The proof works directly with locally constant Galois cocycles. It uses
Frobenius density for the vanishing that MW obtain from characters of
Weil groups.

Put $P=\ker(p:X\to M)$ and $C=\mathbb C^\times$, written additively.
Precomposition with $p$ identifies $D(M)$ with the homomorphisms in
$D(X)=\operatorname{Hom}(X,C)$ that vanish on $P$. The lemmas `extend`
and `descend` use divisibility of $C$ and the quotient universal property,
respectively. The former uses `Langlands.Topology.complexUnitsDivisibleByNat`
and Baer's criterion. Neither argument requires $P$ to be saturated in $X$.

## Injectivity and localization

Restrict the action to any compact group mapping continuously to the
absolute Galois group. Suppose a cocycle of $D(M)$ becomes $\delta a$
for $a\in D(X)$. Then $a|_P$ is invariant. In `invariantExtension`, take
$d$ to be the order of the finite quotient acting faithfully on $X$.
On each basis vector of $P$ choose a $d$-th root of the value of $a$,
using the same choice function for equal values. Extend these assignments
to a character of $X$. Sum its translates over that quotient. Since the
basis is permuted, the sum restricts to $a|_P$ and is invariant on $X$.
Subtracting this invariant extension from $a$ gives a character that
descends to $M$ and has the same coboundary.

`boundaryIff` applies this argument to the pointwise coboundary criterion
of `ProfiniteCohomology.cohomologyπ_one_eq_zero_iff`. The identity map gives
global injectivity. Restriction along the decomposition homomorphisms gives
`shaIff` by `GaloisCohomology.mem_absoluteSha`, testing every finite place
and every real place. Complex places have trivial absolute Galois group.

## Lifting locally trivial classes

Take a cocycle $z$ in $D(X)$ whose class is locally trivial. Its law reads
$$
z(gh)(x)=z(g)(x)+z(h)(g^{-1}x).
$$
In `fixedVanishing` we show $z(g)(x)=0$ whenever $gx=x$. For a decomposition
group this follows from the coboundary formula. For $g=sds^{-1}$, with
$d$ in a decomposition group, evaluate the cocycle at $gs=sd$ on $x$.
This gives $z(g)(x)=z(d)(s^{-1}x)=0$ since $d$ fixes $s^{-1}x$.
The conjugates of local geometric Frobenius lifts are dense by
`GaloisRepresentation.absoluteGeometricFrobeniusDensity`. The open kernel
of the action and local constancy of $z$ allow us to match both the action
and the cocycle value of any given $g$ by such a conjugate.
`PlaceEmbeddings.decompositionHom_standard_finite` identifies the maps
used in this density theorem with the ones in localization.

For each basis vector $x$ of $P$, choose a common representative $r$ of
its orbit and choose $k$ with $kx=r$. In `orbitBoundary` assign to $x$
the value $z(k)(r)$. If also $hx=r$, then $kh^{-1}$ fixes $r$, so the
cocycle identity gives $z(k)(r)=z(h)(r)$. Using $kg$ for $g^{-1}x$
therefore shows that any extension $a$ of the assigned values to $X$
satisfies $z(g)(x)=a(g^{-1}x)-a(x)$ on the basis.

`adjust` subtracts this coboundary. The resulting cocycle vanishes on $P$
and hence takes values in the image of $D(M)$. `liftClass` pulls it back
through the injection. A left inverse on sets preserves local constancy
under postcomposition, and injectivity gives the cocycle identity.
`ProfiniteCohomology.exists_cocycles_one_of_crossedHom` realizes it as a
cocycle in the cochain complex. By `shaIff` its class is locally trivial.
The induced map on the localization kernels is thus bijective and yields
the specified additive equivalence.
