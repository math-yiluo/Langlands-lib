# Prime-integrality at split vertices

`Langlands.Endoscopy.Weighted.Facet.tameVertex` proves
[`TameVertexStatement`](FacetVertex.md). Suppose `WaldspurgerGood N p`
holds, the character lattice $X$ has rank at most $N$, and $e>0$ is
prime to $p$. For any subset $R$ of the absolute roots, a vertex $(v,r)$
for the cuts $r$ and $r-v(\alpha)$, $\alpha\in R$, has
$r\in\mathbb Z_{(p)}$. There is a homomorphism
$u:X\to\mathbb Z_{(p)}$ agreeing with $v$ on every root in $R$.
Here $\mathbb Z_{(p)}$ consists of the rationals whose reduced denominator
is prime to $p$.

The argument adapts Waldspurger, *Endoscopie et changement de
caractéristique*, §1.1, p. 6 and §2.4, Lemma 2.4.1, pp. 20–22,
equations (1)–(6) (`waldspurger-endoscopie-changement-caracteristique-preprint`,
SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
This is the vertex calculation in the split arrangement. We use the
absolute root tests and a common grid $e^{-1}\mathbb Z$. The proof
requires neither a passage to inertia invariants nor a density argument.

## The two root tests

A cut is active if its value at $(v,r)$ belongs to the grid.
`select_roots` chooses a linearly independent family $(\alpha_t)$ of
active roots spanning all active roots in $X_{\mathbb Q}$. Write $L$
for this rational span. For $\chi\in X$ with image in $L$, write
$\chi=\sum_t c_t\alpha_t$ in $X_{\mathbb Q}$.

`expansion_tests` chooses an integral basis of $X$, uses the perfect
pairing to give the cocharacter lattice dual coordinates, and enumerates
all roots. `RootPairing.map` then gives the coordinate datum required by
[`WaldspurgerGood`](GoodPrime.md). Rational independence implies integral
independence of the chosen roots, which is preserved by the coordinates.
[`linearIndependent_corootValues`](GoodPrimeProof.md) gives rational
independence of their vectors of values on all coroots.

`eval_expansion` applies the scalar extension of a toral point to the
expansion of $\chi$. In particular, evaluation on any coroot gives an
integer, the pairing with $\chi$. Thus the saturation test gives
$c_t\in\mathbb Z_{(p)}$ for all $t$. It follows by summation that any
toral point taking prime-integral values on the $\alpha_t$ takes
prime-integral values on $X\cap L$ (`integral_on_span`). When $\chi$ is
a root, the same evaluations give precisely its coroot value vector, so
the affine test says $1-\sum_t c_t$ is zero or a unit at $p$.

## Determining the depth

`unit_direction` extends the rational functional $w(\alpha_t)=1$ from
$L$ to the entire character space and restricts it to $X$.
`integral_depth` uses the direction $(w,1)$. Its depth cut is one, so
by [`IsVertex`](FacetEndpoint.md) some active cut has nonzero value on
this direction. If that cut is depth, $r$ belongs to the grid and is
prime-integral. Otherwise it is a root cut for some active $\beta$.
Writing $\beta=\sum_t c_t\alpha_t$ gives
$1-w(\beta)=1-\sum_t c_t\ne 0$, a unit at $p$ by the affine test.

The functional $rw-v$ takes grid values $r-v(\alpha_t)$ on the selected
roots. Hence it takes a prime-integral value on $\beta$. The identity

$$
r(1-w(\beta))=(r-v(\beta))-(rw-v)(\beta)
$$

is equation (5) expressed using this functional. The first term on the
right belongs to the grid because the cut for $\beta$ is active. The
difference is prime-integral, and multiplying by the inverse of the unit
gives $r\in\mathbb Z_{(p)}$.

## Extending the representative

Now $v(\alpha_t)=r-(r-v(\alpha_t))$ is prime-integral for every $t$.
Thus $v$ takes prime-integral values on $X\cap L$. In `extend_tame`, let
$q:X\to X_{\mathbb Q}/L$ be the natural map. Its image is finitely
generated over $\mathbb Z$ as an image of $X$, and torsion-free as a
subgroup of a rational vector space. It is therefore free. Choose a
section $s$ of the surjection onto that image. Then $1-sq$ projects onto
$\ker q=X\cap L$ and $u=v\circ(1-sq)$ takes prime-integral values on $X$.

All active cuts vanish on $(u-v,0)$, since $u$ agrees with $v$ on
$X\cap L$. Applying `IsVertex` again gives vanishing for every cut, so
$u(\alpha)=v(\alpha)$ for every $\alpha\in R$. The argument allows an
empty family of selected roots and requires no spanning assumption on $R$.
