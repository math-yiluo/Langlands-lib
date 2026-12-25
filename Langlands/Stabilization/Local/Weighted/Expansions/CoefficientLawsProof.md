# Proof of the projection and uniqueness implications

`coefficientLaws` proves [`CoefficientLawsStatement`](CoefficientLaws.md)
in its full universe generality, as the conjunction of `testProjection`,
`testInjection` and `testUniqueness`. The argument combines complex linear
algebra with the scalar germ uniqueness `germUniqueness` of
[`RigidityProof`](RigidityProof.md).

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), II.3.1–2
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`;
printed page $p$ is PDF page $p+28$). The passages used are:

* the equivalence $\simeq$ of germs on admissible domains, printed p. 277;
* II.3.1(2), printed p. 278: a germ in the span of the spaces $U_J$ that is
  equivalent to $0$ is $0$;
* the lemma of II.3.1, printed p. 279, $\mathrm{Ann}^{\tilde G_J}_{\tilde M}
  \subseteq\mathrm{Ann}^{\tilde G}_{\tilde M}$, which its proof deduces from
  the inclusion of the image of $\mathrm{res}^{\tilde G}_{\tilde M}$ in that
  of $\mathrm{res}^{\tilde G_J}_{\tilde M}$;
* the projection in (i) of the proposition of II.3.2 and the proof of
  uniqueness, printed p. 280.

## Normalization

The vector spaces are complex. In the notation of [`Coefficient`](Coefficient.md),
$r:T\to D^*$ is a test pairing and $A_r=\{\gamma\in D:\forall t,\
r(t)(\gamma)=0\}$ is `testAnnihilator r`. In II.3.2, $D$ is
$D_{\mathrm{g\acute eom}}(\mathcal O,\omega)\otimes\mathrm{Mes}(M(F))^*$,
the tests are $I(\tilde G(F),\omega)\otimes\mathrm{Mes}(G(F))$, so the Haar
lines are included in $D$ and $T$, and $A_r$ plays the role of
$\mathrm{Ann}^{\tilde G}_{\mathcal O}$. The analytic part works on the
split torus $(F^\times)^I$ over a nonarchimedean local field $F$ of
characteristic zero, with the absolute value normalized by
$|\varpi|_F=q^{-1}$ for a uniformizer $\varpi$ and residue cardinality $q$.
The coefficient space $U_J$ is spanned by germs at one, modulo Haar-null
sets, of the products
$\prod_i\log|\alpha_i(a)-\alpha_i(a)^{-1}|_F$ (with $\log 0=0$). The
admissible domains are $|\alpha(a)-1|_F>c\,d(a)$ for all $\alpha\in S$, for
a radius $d\ge0$ tending to zero at one with $d\le B\sum_i|a_i-1|_F$ near
one for some $B>0$; here $S$ is the root family of the ambient space and
does not contain $0$.

## Projection

`testProjection` proves `TestProjectionStatement`. If
$\operatorname{im}r\subseteq\operatorname{im}r'$, each $r(t)$ equals some
$r'(t')$ and so vanishes on $A_{r'}$; this gives $A_{r'}\subseteq A_r$, the
linear-algebra step of the lemma of II.3.1. Given this inclusion,
`projectCoefficient` is the identity of $V$ tensored with the quotient map
$D/A_{r'}\to D/A_r$. That map is surjective, by lifting a class to a
representative in $D$, and `LinearMap.lTensor_surjective` keeps it
surjective after tensoring with $V$. For tests with $r(t)=r'(t')$, both
sides of the test identity send $v\otimes[\gamma]$ to $r(t)(\gamma)\,v$.
Pure tensors generate the tensor product under addition
(`TensorProduct.inductionOn`), and both sides are additive, so the identity
holds for every element.

## Injectivity

`testInjection` proves `TestInjectionStatement`. The map
`evaluateQuotient r` from $D/A_r$ to $T^*$ is injective, because it is the
first isomorphism theorem $D/\ker\cong\operatorname{im}$ followed by the
inclusion of the image. Every complex vector space is flat, so
`Module.Flat.rTensor_preserves_injective_linearMap` keeps it injective
after tensoring with $V$. For finite-dimensional $V$ the contraction
$T^*\otimes V\to\operatorname{Hom}(T,V)$ is bijective by
`dualTensorHom_bijective_of_finite_projective_right`, with no finiteness
assumption on $T$ or $D$. Precomposing with the switch of tensor factors
gives injectivity of `testCoefficient`, which is defined as this composite.

## Scalar uniqueness

`testUniqueness` proves `TestUniquenessStatement`.

`U_le_logSpan` shows that for $S'\subseteq S$ the space $U_J$ built from
$S'$ lies in the image in germs of the full logarithmic span `logSpan F S`.
For length $n=0$ the empty product is the constant one, which is a
generator of that span. For $n>0$ a family of roots of $S'$ that is
linearly independent over $\mathbb R$ is also such a family of roots of $S$,
so its product is one of the generators `products F S`.

`germEquivalent_iff` shows that on this image `GermEquivalent S d` is
equality. If representatives $f,g$ of $x,y$ have a power-saving
difference, the germ of $f-g$ is $x-y$, which lies in the image, and
$f-g$ is equivalent to $0$. Then `germUniqueness`, the Lean form of
II.3.1(2), gives $x-y=0$; its hypotheses $0\notin S$, `IsRadius d` and the
bound by $B\sum_i|a_i-1|_F$ are those of the statement. Conversely, a germ
$x=[f]$ is equivalent to itself through the pair $(f,f)$: the difference
is zero, bounded by $1\cdot d(a)^1$ because $d\ge0$.

For $x,y\in U_J\otimes(D/A_r)$, the values `testCoefficient … x t` lie in
$U_J$, so equivalence of every tested value means equality of the two
linear maps $T\to U_J$. The space $U_J$ is finite-dimensional by
`U_finite` of [`LatticeLawsProof`](LatticeLawsProof.md), and
`testInjection` gives $x=y$; the converse is immediate.

This is the uniqueness argument on p. 280. There the coefficient is
expanded in a basis $(u_k)$ of $U_J$ as $\sum_k u_k(a)\gamma_k$, the germs
$\sum_k u_k(a)I^{\tilde G}(\gamma_k^{\tilde G},f)$ are determined up to
equivalence for each test $f$, and this determines the $\gamma_k$ modulo
$\mathrm{Ann}^{\tilde G}_{\mathcal O}$. The printed proof cites II.3.1(3);
the case used, a germ of $U_J$ equivalent to the constant $0$, is a special
case of II.3.1(2), which is the form applied here. The Lean proof uses
injectivity of the test pairing in place of a basis, so it does not need
the logarithmic products to be linearly independent; by the example on
p. 277 they need not be.
