# Wall zeros and the greatest monodromy label

`Langlands.Ngo.Hitchin.maximalMonodromy` proves
[`MaximalMonodromyStatement`](MaximalMonodromy.md). The key geometric
step is to find a single section of $D$ that vanishes somewhere and is
nonzero somewhere. Its pullback has both properties too, which rules out
a trivialization of $f^*D$.

## Why the pullback is nontrivial

Write $U(t)$ for `trivializationOpen` of a section $t$, the open where it
is a frame. By Riemann–Roch in `Curve.h_zero_eq`, the bound
$\deg D>2g_X$ gives

$$
\dim_k H^0(X,D)=\deg D+1-g_X>0.
$$

In `exists_partial_frame`, `Scheme.Modules.exists_ne_zero_of_nontrivial_H_zero`
gives a nonzero morphism $\mathcal O_X\to D$. Let $t$ be the corresponding
section under `sectionHomEquiv`. Smoothness over the field makes $X$
reduced, so `LineBundle.eq_zero_of_trivializationOpen_eq_bot` rules out
$U(t)=\varnothing$. If $U(t)=X$, the section morphism would be an
isomorphism. By `Scheme.Modules.degree_congr` and `Scheme.Modules.degree_unit`
this would give $\deg D=0$.

Now `Curve.constants` identifies the global functions of $C$ with $k$.
Suppose $f^*D$ were trivial. In `pullback_nontrivial`, transport $f^*t$
through a trivialization to a global function $a$ on $C$. The lemmas
`trivializationOpen_mapIso` and `lineBundlePullbackSectionOpen` give

$$
U(a)=U(f^*t)=f^{-1}(U(t)).
$$

If $a=0$ then $U(a)$ is empty. Otherwise $a$ is a unit and $U(a)=C$.
Since $f$ is surjective, inverse image is injective on opens. Either
case contradicts the two properties of $U(t)$.

## A rational zero for every wall section

`wallSection_has_zero_of_isField` applies `exists_rational_zero` to $f^*D$.
It only requires that the source of the surjection is locally of finite
type over $k$ with a field of global functions. In particular this works
for proper integral schemes by `isField_of_universallyClosed`. In the smooth
curve setting `wallSection_has_zero` supplies the field condition using
`Curve.constants` as above. For an
arbitrary wall section $s$, its frame open has nonempty closed complement
because a global frame would trivialize the bundle. The scheme $C$ is
locally of finite type over a field and hence Jacobson. The complement
therefore contains a closed point. Since $k$ is algebraically closed,
`ClosedRationalPoints.exists_rationalPoint_of_isClosed` realizes it by a
$k$-point $y$ over the given base. The criterion `vanishesAlong_field_iff`
and `pullbackSection_eq_zero_iff` turn membership in the complement into
the equality of module morphisms $y^*s=0$.

## The pair on the greatest stratum

Geometric connectedness gives connectedness of $C$, so the component of
$x$ is all of $C$ and `componentStabilizer` is $G$. For each $r\in R$,
choose its wall section and a rational zero $y$. The hypothesis gives
$y\gg (\rho(r)).\mathrm{hom}=y$ as scheme morphisms. Since $k$ is
algebraically closed, $y$ itself is a geometric fixed point on the marked
component. Thus each $r$ belongs to the generating set of
`componentInertia`. Taking subgroup closures gives $H\le I_x$, and the
assumed reverse inclusion yields $(I_x,W_x)=(H,G)$.

Choose $j$ where the pair occurs and use `FrontierStratification.exists_generic`
to obtain a greatest index $i$ on the irreducible parameter space.
Monotonicity and the first-coordinate bound give
$(H,G)=F(j)\le F(i)\le(H,G)$.

This is the attainment argument of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 5.4.8, printed p. 97
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
In the cameral application the generators are reflections and the walls
are root hyperplanes. The statement takes the connected cover, the
fixed-point implication on each wall, and the monotone labelling with
the specified pair in its range as hypotheses.
