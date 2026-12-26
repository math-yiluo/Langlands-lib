# From a single twist to the split action at every normalizing point

`normalizerSplit` proves `NormalizerSplitStatement`. The two main issues
are the preservation of the split part of a Levi and the independence
of the restriction from the parabolic used in the elliptic parameter.

## Preservation of the split part

`NormalizerSplit.maps_split` treats a group automorphism $a$ carrying
the Levi of $P$ to the Levi of $Q$, together with a Lie automorphism
$\varphi$ compatible with exponentiation and preserving the ambient
Lie split component. Membership in the Levi Lie algebra is equivalent
to membership of the whole one-parameter subgroup in the Levi subgroup.
For the reverse implication differentiate the commutation relations
with each split vector. Thus $\varphi$ transports Levi Lie algebras.

Take $Y$ in the split part of $P$. Its image $H$ commutes with the target
Levi Lie algebra and belongs to it. This algebra is stable under the
adjoint $\dagger$, so $[H,H^\dagger]=0$. If $[H,V]=rV$ with $r$ real,
set $Z=[H^\dagger,V]-rV$. Then $[H,Z]=rZ$. Moving the bracket across
the positive adjoint form gives
\[
  (Z,Z)=(V,[H,Z])-r(V,Z)=0.
\]
Consequently $[H^\dagger,V]=rV$. The images of the real restricted
weight spaces of $P$ span the ambient Lie algebra, so $H^\dagger-H$
is central.

The central and derived ideals are complementary. Both are preserved by
every Lie automorphism, in particular by the real Cartan involution
$X \mapsto -X^\dagger$ from `ExteriorCartanInvolution`. They are therefore
stable under $\dagger$. Since $Y$ is self-adjoint, its central component is
self-adjoint and belongs to the Lie split component. Its image is again
self-adjoint by hypothesis. Thus $H^\dagger-H$ belongs to the derived
ideal as well, and vanishes. The defining maximality property of the
split part of $Q$ now places $H$ in that split part.

## The central period and the fibre

At $\gamma=g\delta$ the Lie action is $\operatorname{Ad}(g)\theta$.
By `innerTypeLieCenter` it agrees with $\theta$ on the Lie centre. The
same result shows that one-parameter subgroups from the Lie centre lie
in the group centre. Differentiate the assumed period identity on
those subgroups at zero to obtain a period on the Lie centre.
`splitActions_finite` now gives a finite set of periodic linear maps
containing all the required split actions.

For two parabolic pairs with the same Levi, apply `maps_split` to the
identity in both directions. Their split parts coincide, so the regularity
condition and the scalar split exponent in the definition of ellipticity
transport to the specified pair. This is `NormalizerSplit.regular_exponent`.
The given unitary identification on the zero Levi, together with the
split exponent and the induced split action, then supplies `OverZeroLevi`.
The finite set in `ellipticRestriction` contains the required fibre.
