# The covered L-embedding and change of lift

`matrixLMap` proves `MatrixLMapStatement` for a given matrix label
$p=(z,c)$ and embedded dual torus. It realizes the map of Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
(3.1.4), p. 47, for normalized locally constant lifts of the **same**
adjoint cochain $c$. The transition is the one in (2.6.2), p. 33.

## A common action and centre

Write $H$ for `B.dual`, $E$ for `B.group`, and $i(h)=(h,1)$ for the
kernel inclusion in $E$. The theorem `centralDefect` supplies a normalized
locally constant lift $l$ with $f^*l=c$. Given one lift, `matrixCorrection`
shows that for every such lift the continuous section

$$
s_l(w)=\big(j(l(w))^{-1}m(w),w\big)
$$

induces the same jointly continuous action $\theta$ on $H$. Its matrix
part permutes the given root parametrizations by $\pi$ with multiplier
one, and its conjugation on the torus is the prescribed dual action.

Let $J$ denote $j$ with values in $H$. The proof identifies the analytic
dual of $M$ with the centre of $H$ by $C(a)=J(g^*a)$. To see that $g^*$
is an embedding, choose $d(x)$ with $g(d(x))=x$ for every $x\in M$.
Evaluating at $d(x)$ recovers the $x$-coordinate of a character from its
pullback. This recovery is continuous in the evaluation topology, so
`pull_embedding` gives the claim. Composing with the given embedding of
the torus gives an embedding $C$. Its image is central since $gf=0$.
Conversely, every central element has the form $J(a)$ with $a$ trivial
on $f(N)=\ker g$. In `lift_character`, `MonoidHom.liftOfSurjective`
factors $a$ through $g$, proving the reverse inclusion.

The torus action and `analyticPull_smul` give $\theta_w(C(a))=C(w\cdot a)$.
Thus `sectionTwist` applies with the identity map on $\Gamma$. It gives
one split dual extension $A$ with centre map $C$, the topological group
structure on the semidirect product and `CoveredLGroup.Law` for every twist.

## Realization and image

For each lift $l$, `centralDefect` gives a unique central two-cocycle $t$
with $g^*t=z(\partial l)^{-1}$. Applying $J$ to this equation in `factor_eq`
identifies the factor in `matrixCorrection` and gives

$$
s_l(w)s_l(v)=i(C(t(w,v)))s_l(wv).
$$

Together with continuity and the action this proves `HasSectionFactor`.
The realization in `sectionTwist` is therefore a topological group
isomorphism $e_l$ from `CoveredLGroup A t` onto $E$. Composing with the
inclusion of $E$ in $L$ gives the homomorphism $\xi_l$ whose ambient
coordinates are

$$
i(h)s_l(w)=\big(h\,j(l(w))^{-1}m(w),w\big).
$$

These coordinates determine the map pointwise. The subgroup topologies
make the inclusion an embedding, and $e_l^{-1}$ supplies a preimage of
every point of $E$. Hence $\xi_l$ is a topological embedding with ambient
range exactly $E$, so its own kernel is trivial. The realization also
preserves projection to $\Gamma$ and sends each $h\in H$ included in
the kernel of that projection to $(h,1)$.

## Change of lift

Given another lift $k$ with factor $t'$, `centralDefect` supplies a
normalized locally constant cochain $b$ with $g^*b=l^{-1}k$ and
$t=t'\partial b$. In `compare_sections` the identity

$$
j(l(w)^{-1}k(w))\, j(k(w))^{-1}m(w)=j(l(w))^{-1}m(w)
$$

gives $s_l(w)=i(C(b(w)))s_k(w)$. The transition from `sectionTwist`
sends $(h,w)$ to $(C(b(w))h,w)$ and satisfies $e_k T=e_l$.
Centrality in $H$ lets one write the first coordinate as $h C(b(w))$
as in (2.6.2). Finally `transport` uses injectivity of the subgroup
inclusion to transfer the commuting equation and uniqueness to $L$,
giving `MatrixLMapTransition` with $\xi_k T=\xi_l$.
