# Uniqueness of the geometric source class of a norm

`Langlands.Endoscopy.SimultaneousTransfer.normClass` proves
[`NormClassStatement`](GeometricNorm.md). Fix a `NormChart` over an
algebraically closed field of characteristic zero and assume
`WeylCompatibility`. If both $p_1$ and $p_2$ are `Related` to the same
$\delta$, then some $q\in G(K)$ satisfies $q^{-1}p_1\alpha(q)=p_2$.
The conclusion gives uniqueness of the geometric source class whenever a
match exists. It requires no regularity and gives no conjugacy assertion
over a smaller field.

## Passing to a target normalizer

Write $T\subset G$ and $T'\subset H$ for the pinned tori, suppressing their
inclusions on points. The chart uses the right action
$C_x^\alpha(p)=x^{-1}p\alpha(x)$. The two witnesses for `Related` give

$$
p_i=C_{x_i}^\alpha(t_i e),\qquad
\delta=C_{y_i}^\theta(z_i e'),\qquad z_i=\xi(t_i).
$$

By `conj_at_origin`,
$C_y^\theta(z e')=y^{-1}z\,\operatorname{Ad}(e'\theta)(y)e'$.
The chart's `central` identity makes this $y^{-1}zy e'$. Cancelling $e'$
gives $gz_1g^{-1}=z_2$ for $g=y_2y_1^{-1}$ (`target_conjugator`).

The key point of `normalizer_conjugator` is that both $T'$ and
$gT'g^{-1}$ contain $z_2$. Represent $C=Z_H(z_2)$ by the closed fixed
subgroup of the inner automorphism of $z_2$. The affine group $H$ is smooth
by the pinning, so this closed subgroup is affine and locally of finite type.
[Cartier smoothness](../../GroupScheme/AffineCartierSmoothProof.md) applies
in characteristic zero. Each torus embedding factors through $C$ because
inner conjugation by a point of a commutative group scheme is trivial.
Connectedness gives a further factorization through $C^\circ$ by
`IdentityComponent.factor`. Both tori remain maximal there by
`IsMaximalTorus.of_comp`.

Apply [maximal-torus conjugacy](../../GroupScheme/Absolute/MaximalTorusConjugacyProof.md)
in $C^\circ$ to find $m\in C^\circ(K)$ carrying $gT'g^{-1}$ to $T'$.
Then $n=mg$ normalizes $T'$ and still satisfies $nz_1n^{-1}=z_2$.
The torus isomorphism supplied by conjugacy and its inverse give the two
pointwise range inclusions in `WeylCompatibility` via `normalizer_range`.

## Lifting and correcting the source representative

Apply `WeylCompatibility` to $n^{-1}$ since its action in the chart is
$z\mapsto nzn^{-1}$. This gives $x$ fixing $e$ under twisted conjugation
and $t\in T(K)$ with $x^{-1}t_1x=t$ and $\xi(t)=\xi(t_2)$. The last
equality uses injectivity on points of the closed embedding $T'\to H$.
Thus `conj_fixing_origin` gives $C_x^\alpha(t_1e)=te$.

In `kernel_conjugator` the kernel formula supplies $s\in T(K)$ such that
$t t_2^{-1}=s\,a(s)^{-1}$. The square of the pinned isomorphism and the
chart's `pinned` identity give $e\alpha(s)e^{-1}=a(s)$. Since the torus
is commutative,

$$
C_s^\alpha(te)=s^{-1}t\,a(s)e=t_2e.
$$

Finally `TwistedSpace.conj_mul` composes the actions in the order
$x_1^{-1},x,s,x_2$, so $q=x_1^{-1}xsx_2$ is the required conjugator.

## Source and scope

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.1.8, pp. 11–12, describes the map from endoscopic semisimple classes to
source classes using the quotient by $(1-a)T$ and the Weyl actions.
I.1.10, pp. 13–14, condition (6), gives the representative $\xi(t)e'$.
The proof establishes the uniqueness part for the supplied chart. The
transfer image theorem of I.4.11(i), pp. 95–96, is a separate application.
The volume is `moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
