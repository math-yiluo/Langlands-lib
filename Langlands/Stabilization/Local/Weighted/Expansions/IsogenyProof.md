# Proof of the isogeny pullback

`isogeny` proves `IsogenyStatement` in its full universe generality. The
statement is the split coordinate form of the injections in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (Progress in
Mathematics 316, Birkhäuser, 2016), II.3.8, printed pp. 292–294: the paragraph
following (1) on p. 293 deduces from $\beta\mapsto\beta\circ\xi$ an injection
$\mathcal J^{\tilde G'}_{\tilde M'}(\mathcal B^{\tilde G}_{\mathcal O})\to
\mathcal J^{\tilde G}_{\tilde M}$, $J'\mapsto J$, and for $J'\mapsto J$ the
injection $U_{J'}\to U_J$, $u'\mapsto u'\circ\xi$. Assertion (1) itself, that
$\beta\circ\xi$ is a root, is not proved here: its split coordinate form is the
hypothesis that $b$ maps $S'$ into $S$ with matching characters.

## Normalization

The roots of $S'$ and $S$ are written in split coordinates by integral
numerators $m\in\mathbb Z^K$ and $b(m)\in\mathbb Z^I$; for `rationalU` they
are numerators over one common positive denominator $N$, as in
`RationalSpace`. The comparison of characters is
`eval m (ξ a) = eval (b m) a`, with exponent one. All logarithms in `U` and
`rationalU` are taken of the residue-normalized absolute value of the same
field $F$, and germs are taken along `atOne`, the neighborhood filter of one
intersected with the Haar almost everywhere filter.

## Filters at one

Continuity of $\xi$ gives $\xi_*\mathcal N(1)\le\mathcal N(1)$. Conversely,
$\xi\circ\psi$ is the $d$-th power map, whose image filter at one is the
neighborhood filter by `powerChart`, and $\psi_*\mathcal N(1)\le\mathcal N(1)$
by continuity of $\psi$. Hence
$\mathcal N(1)=\xi_*\psi_*\mathcal N(1)\le\xi_*\mathcal N(1)$. Equality of
these filters makes $\xi$ an open map, by the neighborhood criterion for group
homomorphisms.

In the other composite, $\psi\circ\xi$ is again the $d$-th power map. On $F$
the map $x\mapsto x^d$ has strict derivative $d\ne0$ at one, since $F$ has
characteristic zero, so the inverse function theorem makes it injective on a
neighborhood of one. Requiring every coordinate to lie in that neighborhood
gives a neighborhood $W$ of one in the torus on which $\xi$ is injective,
because $\xi(x)=\xi(y)$ implies $x^d=y^d$.

The private lemma `map_local` shows: for an open embedding $f$ of a locally
compact second countable group into a topological group, both with Haar
measures, $f_*(\mathcal N(1)\sqcap\mathrm{ae}\,\mu)=\mathcal N(1)\sqcap
\mathrm{ae}\,\nu$. The pullback of $\nu$ is a Haar measure, hence has the same
null sets as $\mu$; its pushforward recovers $\nu$ restricted to the open
image, and intersecting with the neighborhood filter removes the restriction.

Since $F^\times$ is totally disconnected, the torus is locally profinite, and
van Dantzig's theorem gives a compact open subgroup $V\subseteq W$. Its
inclusion is an open embedding; so is the restriction of $\xi$ to $V$, being
continuous, injective and open. Applying `map_local` to both embeddings
gives $\xi_*\,\mathtt{atOne}_I=\mathtt{atOne}_K$.

## The equivalence on germs

Precomposition with $\xi$ is a complex linear map of germ spaces, well
defined because $\xi$ tends from `atOne` to `atOne`. It is injective because
the image filter equals the target filter: eventual equality of
$v\circ\xi$ and $w\circ\xi$ along $\mathtt{atOne}_I$ is eventual equality of
$v$ and $w$ along $\xi_*\,\mathtt{atOne}_I=\mathtt{atOne}_K$. It is
surjective: for a representative $f$ on the source torus of $\xi$, let
$\xi^{-1}$ be a left inverse of $\xi$ on $W$; then $(f\circ\xi^{-1})\circ\xi$
agrees with $f$ on $W$, and $W$ belongs to $\mathtt{atOne}_I$.

## Lattice classes and logarithmic germs

Because $B$ is injective and agrees with $b$ on integral vectors, $b$ is
injective, and so is the image map on integral submodules. For a permitted
list $m$ in $S'$, the list $b\circ m$ lies in $S$, and it is independent over
$\mathbb R$ because the injective linear map $B$ preserves independence.
The integral span of $b\circ m$ is the image under $b$ of the span of $m$.
This sends a class of length $n$ to a class of length $n$.

For each generating product of $U_{J'}$, the equalities
`eval (m i) (ξ a) = eval (b (m i)) a` give
`monomial m ∘ ξ = monomial (b ∘ m)` pointwise. The equivalence therefore
sends each generator of `U F S' n J` to a generator of `U F S n (J.map b)`,
which gives the inclusion of spans.

For $N>0$, `rationalSpaceLaws` provides equivalences $e_N$ on each germ space,
given by precomposition with the $N$-th power map, that carry `rationalU` onto
`U` for the same class. Since $\xi$ is a homomorphism,
$\xi(t^N)=\xi(t)^N$, so $e_N$ commutes with precomposition by $\xi$. Applying
$e_N$ on the source torus, the image of the rational space for $J'$ becomes
the image of $U_{J'}$, which lies in $U_{b(J')}$, the image under $e_N$ of the
rational space for $b(J')$. Injectivity of $e_N$ gives the rational
inclusion.
