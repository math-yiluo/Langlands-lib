# Change of representative in a normalized weighted Lie integral

`Langlands.Endoscopy.Weighted.lieClassChange` proves
[`LieClassChangeStatement`](LieIntegral.md). Let $G$ act on the left on a
Lie algebra $L$ over a nonarchimedean local field $F$, and let $x,y\in L$ with
$y=r x$ for some $r\in G$ and $y=e(x)$ for a Lie algebra automorphism $e$ of $L$.
Write $G_x\backslash G$ and $G_y\backslash G$ for the quotients by the stabilizers
on the left. Let $E\colon G_x\backslash G\to G_y\backslash G$ be a measurable
equivalence with $E[g]=[rg]$ that carries $\nu$ to $\nu'$. Suppose further that
at each coset $q$ the new vertices are $Y'_P(E q)=t_q+Y_P(q)$ for one vector $t_q$.
Then for every test $f$ and every real Haar measure $\mu$,

$$
|D(x)|^{1/2}\int_{G_x\backslash G} v_\mu(Y(q))\,f(g_q^{-1}x)\,d\nu(q)
=|D(y)|^{1/2}\int_{G_y\backslash G} v_\mu(Y'(q'))\,f(g_{q'}^{-1}y)\,d\nu'(q'),
$$

where $v_\mu$ is [`arthurWeight`](ArthurWeight.md), $g_q$ is any representative
of $q$, and $D$ is `lieDiscriminant`, as in
[`weightedLieIntegral`](HyperspecialUnit.md). No integrability is needed: the
two integrands correspond under $E$, so the two Bochner integrals agree whether
or not they are integrable. The module proves three lemmas and then
combines them.

## The discriminant

`lieDiscriminant_lieEquiv` states that $D(e x)=D(x)$ for any Lie algebra
automorphism $e$ over any field. Put $A=\operatorname{ad}x$ and
$B=\operatorname{ad}(e x)$. Since $e$ preserves brackets,
$B(e z)=[e x,e z]=e[x,z]=e(A z)$ for every $z$. Hence $e$ maps $\ker A$ onto
$\ker B$: $z\in\ker B$ exactly when $e(A(e^{-1}z))=0$, that is, when
$e^{-1}z\in\ker A$. The equivalence of quotients
`Submodule.Quotient.equiv` $\bar e\colon L/\ker A\to L/\ker B$ then satisfies
$\bar B=\bar e\,\bar A\,\bar e^{-1}$ for the endomorphisms induced on the
quotients; the identity is checked on classes of elements with
`Submodule.linearMap_qext`. `LinearMap.det_conj` gives
$\det\bar B=\det\bar A$. In `lieClassChange` this is applied with $e x=y$, so
the two square-root prefactors `lieDiscriminantFactor` coincide. The argument
uses only the Lie automorphism, not the group element $r$.

## The orbit points

`orbitFunction_change` states that
`orbitFunction G y f (E q) = orbitFunction G x f q` for every map $E$ with
$E[g]=[rg]$ and $r x=y$. By induction on the quotient it suffices to take
$q=[g]$. Then [`orbitFunction`](../ActionOrbital.md) evaluates $f$ at
$(rg)^{-1}y=g^{-1}r^{-1}r x=g^{-1}x$ on the left and at $g^{-1}x$ on the right.

## Translation of the vertices

`arthurWeight_add_const` states that $v_\mu((t+y_P)_P)=v_\mu(y)$. It is the
special case of [`weightTransport`](WeightTransportProof.md) with the identity
equivalence, Haar multiplier $c=1$ and dilation $r=1$; the hypothesis
$\mu=1\cdot\mathrm{id}_*\mu$ holds by `Measure.map_id`, and the factor
$1\cdot 1^{d}$ disappears.

## Assembly

After unfolding `weightedLieIntegral`, the discriminant lemma identifies the two
prefactors. Since $E$ is a measure-preserving measurable equivalence,
`MeasurePreserving.integral_comp'` rewrites the integral over
$G_y\backslash G$ against $\nu'$ as the integral over $G_x\backslash G$ against
$\nu$ of the integrand composed with $E$. At each coset $q$, the translation
hypothesis and `arthurWeight_add_const` give $v_\mu(Y'(Eq))=v_\mu(Y(q))$, and
`orbitFunction_change` identifies the test values. So the two
`arthurIntegrand` functions agree pointwise and the integrals are equal.
