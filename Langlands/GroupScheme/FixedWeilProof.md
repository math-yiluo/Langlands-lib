# Smooth affine groups for the diagonal fixed Weil functor

`Langlands.GroupScheme.FixedWeil.representation` proves
`RepresentationStatement` for a finite projective commutative $R$-algebra $B$,
a finite free integral lattice $X$ and a finite group $W$ whose order is a
unit in $R$. The actions are the given $R$-algebra action $\rho$ on $B$
and integral linear action $\tau$ on $X$.

The construction is the affine split-torus case of the diagonal fixed
Weil restriction used by Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), p. 33, Lemma 2.4.1 and the preceding
paragraphs. On p. 49, Proposition 3.8.2 uses the same smooth group construction
on the normalized cameral cover. The identification with a Néron model there
is a separate assertion.

## Unrestricted points

Write $B[X]$ for `AddMonoidAlgebra B X`. Choosing a basis of $X$ exhibits
its diagonalizable group as a split torus by `Diagonalizable.isSplitTorus`.
The torus is smooth, so `Corepresented.smooth_groupScheme_iff` gives
smoothness of $B[X]$ over $B$. In particular it is finitely presented.
The proof takes the affine Weil restriction algebra
$D=\operatorname{Res}_{B/R}(B[X])$ of `Langlands.Algebra.WeilRestriction`.
The finite projective hypothesis on $B$ allows `WeilRestriction.instSmooth`
to give smoothness of $D$ over $R$.

For a test algebra $A$, `weilCorepresentation` composes the natural bijections
$$
\operatorname{Hom}_{R\text{-alg}}(D,A)
\simeq \operatorname{Hom}_{B\text{-alg}}(B[X], B\otimes_R A)
\simeq \operatorname{Hom}(X,(B\otimes_R A)^\times).
$$
The second evaluates on monomials. Naturality follows by applying
`WeilRestriction.homEquiv_comp` to each monomial.

## Diagonal action and fixed equations

On the character group, `diagonal` sends $\chi$ to
$$
(a_w\chi)(x)=(\rho(w)\otimes 1)\bigl(\chi(\tau(w^{-1})x)\bigr).
$$
The action on coefficients commutes with change of test algebra. Tensor
composition and the reversal of order under inversion give $a_s a_t=a_{st}$.
Evaluating at $\tau(w)x$ shows that fixedness is precisely the equivariance
condition defining `points`, and substituting $\tau(w^{-1})x$ gives the converse.

In `exists_cut`, the image under $a_w$ of the universal point determines an
endomorphism $\theta_w$ of $D$. By `Corepresented.endomorphismCoordinateMap_comp`,
the action on a point with coordinates $f:D\to A$ is precomposition
with $\theta_w$. Thus $\theta_t\circ\theta_s=\theta_{st}$.
For a finite set $S$ of algebra generators of $D$, `exists_fixedIdeal` takes
$$
J=(\theta_w(z)-z\mid w\in W,\ z\in S).
$$
An algebra map kills $J$ exactly when $f\circ\theta_w=f$ for every $w$,
since equality on $S$ suffices. The finite generating family for $J$ ensures
that $D/J$ remains finitely presented over an arbitrary base ring.

## Smoothness of the fixed quotient

`exists_smooth_fixedIdeal` proves the square-zero lifting property directly
in coordinates. Let $q:D\to D/J$ be the quotient map, $I^2=0$ in an
$R$-algebra $C$, and $f:D/J\to C/I$ an algebra map. Smoothness of $D$
gives a lift $g_0:D\to C$ of $f\circ q$. All maps $g_w=g_0\circ\theta_w$
reduce to $f\circ q$, since $q\circ\theta_w=q$. Put
$$
k(x)=|W|^{-1}\sum_{w\in W}g_w(x).
$$
This average preserves sums and scalars and has the same reduction.
For each $w$, both $g_w(x)-k(x)$ and $g_w(y)-k(y)$ lie in $I$. Their
product vanishes, so
$$
g_w(xy)=g_w(x)k(y)+k(x)g_w(y)-k(x)k(y).
$$
Averaging this identity proves $k(xy)=k(x)k(y)$ in `average_mul`.
Precomposition with $\theta_s$ permutes the summands by $t\mapsto st$,
so $k$ kills $J$ and induces the required lift of $f$. Formal smoothness
and finite presentation now give smoothness.

## Group laws and inclusion

`Corepresented.commGroupScheme` equips both spectra with the commutative
group structures from the point functors. For $\operatorname{Spec}(D/J)$
the representing bijection is `Corepresented.cutCorepresentableBy` restricted
to the equivariant points. The homomorphism `Corepresented.cutHom` is the
closed immersion induced by $q$. The natural isomorphisms `comparison` use
`Corepresented.affinePointsEquiv` on each affine test. Under these isomorphisms,
`Corepresented.groupSchemeMap_affinePoints` identifies the map on points with
the subgroup inclusion `inclusion ρ τ`.
