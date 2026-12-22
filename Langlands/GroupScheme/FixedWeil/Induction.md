# Induction for equivariant characters

The fixed points of a Weil restriction along a cover that splits into
translates of one component are computed on that component alone. This is
the standard Frobenius reciprocity for invariants of induced modules
(Shapiro's lemma in degree zero). It is used when a cameral cover over a
formal disc, as in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.8.1, splits into translates of one component. This module states and
proves it for groups of characters, with no geometry.

## Equivariant characters

Let $X$ be an abelian group and $K$ a group acting on $X$ by integral
linear automorphisms $\sigma$. Let $N$ be a commutative group and
$b : K \to \operatorname{End}(N)$ any family of endomorphisms. Then
`fixedHoms σ b` is the subgroup of homomorphisms
$\chi : X \to N$ (with $X$ written multiplicatively) satisfying
$$
\chi(\sigma(k)x) = b(k)\bigl(\chi(x)\bigr) \qquad (k\in K,\ x\in X).
$$
When $N = (B\otimes_R A)^\times$ and $b(w)$ is the action of $w$ on units
through `FixedWeil.act ρ A w`, this subgroup is by definition
`FixedWeil.points ρ τ A`.

## Induced groups

Let $\iota : H \to G$ be a homomorphism of groups (typically the inclusion of
a subgroup), let $G$ act on $X$ through $\tau$, let
$a(g)$ be endomorphisms of a commutative group $M$, let $a'(h)$ be
endomorphisms of a commutative group $M'$ for $h \in H$, and let
$p : M \to M'$ be a homomorphism. The proposition `IsInduced ι a a' p` says
that $M$ is induced from $M'$: for every function $f : G \to M'$ with
$f(g\,\iota(h)) = a'(h^{-1})(f(g))$ for $g \in G$, $h \in H$, there is a unique
$m \in M$ with $p(a(g^{-1})m) = f(g)$ for all $g$. For instance, if $M$ is
a product of copies of $M'$ indexed by the cosets $G/\iota(H)$, with $G$
permuting the copies, and $p$ is the projection to the copy of the trivial
coset, this is the usual description of an induced module.

If $p$ intertwines $a(\iota(h))$ with $a'(h)$ for $h \in H$, composing with $p$
sends a $G$-equivariant character with values in $M$ to an $H$-equivariant
character with values in $M'$, where $H$ acts on $X$ through
$\tau\circ\iota$. This is the homomorphism `restrict hp`, and `restrict_apply`
records its value.

## Frobenius reciprocity

`restrict_bijective` states that `restrict hp` is bijective when $a$ is an
action, that is, $a(gg') = a(g)\circ a(g')$ and $a(1)$ is the identity, and
`IsInduced ι a a' p` holds.

The Lean proof works one lattice vector at a time. For an $H$-equivariant
character $\chi'$ and $x \in X$, the function
$g \mapsto \chi'(\tau(g^{-1})x)$ satisfies the equivariance condition of
`IsInduced`. For injectivity, the values at $x$ of two $G$-equivariant
characters with the same restriction both solve the problem defined by this
function, so they are equal by uniqueness. For surjectivity, let $m(x)$ be
the unique solution. Uniqueness shows that $m$ is additive and that
$m(\tau(k)x) = a(k)(m(x))$, because both sides solve the same problem.
Thus $m$ is a $G$-equivariant character, and evaluating its defining
property at $g = 1$ shows that it restricts to $\chi'$.

## A criterion with coset representatives

`isInduced_of_section` gives the usual way to check `IsInduced`. Let
$s : I \to G$ be a family with every $g \in G$ of the form $s(i)\,\iota(h)$,
and assume that $m \mapsto \bigl(p(a(s(i)^{-1})m)\bigr)_{i\in I}$ is a
bijection from $M$ onto $\prod_I M'$. If $a(gg') = a(g)\circ a(g')$ and $p$
intertwines $a(\iota(h))$ with $a'(h)$, then `IsInduced ι a a' p` holds. Given
an equivariant $f$, the solution $m$ is the preimage of $(f(s(i)))_i$; for
$g = s(i)\,\iota(h)$ the two hypotheses give
$p(a(g^{-1})m) = a'(h^{-1})\,f(s(i)) = f(g)$. Uniqueness is injectivity of
the bijection.
