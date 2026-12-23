# Dual Tits elements under a change of pinning

This module proves the group-theoretic lemmas behind the change-of-pinning clause of the canonical
L-embedding of Kaletha, *On L-embeddings and double covers of tori over local fields*, §4.1. Two
pinnings of the dual group that differ by an inner automorphism $\operatorname{Int}(g)$ and a
relabelling of the base by a Weyl element $\mu$ give two canonical embeddings, and the module
supplies what is needed to show that they are conjugate:

- dual Tits elements (`TransferFactor.IsDualTitsElement`, the products of simple Tits elements
  along a reduced word) are carried to dual Tits elements by a change of pinning;
- the points of the dual torus separate the cocharacters, so an automorphism of the root pairing
  is determined by its action on the dual torus, and a Tits element of $\omega$ acts on the torus
  as $\omega$;
- a section of a dual splitting that acts on the torus by an automorphism $\tau$ carries the simple
  root homomorphism of $\alpha$ to that of $\tau\alpha$;
- an identity in an abstract group which, given the Tits product laws and the sign identity
  `autDual_gauge_mul_eq_titsSigns` of `Langlands.Endoscopy.Cover.CanonicalEmbeddingSigns`, gives
  the conjugacy of the two embeddings.

Everything lives in the namespace `Langlands.Endoscopy.Cover.CanonicalEmbedding`. The ambient
group is a subgroup `grp` of `ComplexGL n × W` for a group `W`, the root pairing is
`P : RootPairing ι ℤ X Y`, and the dual torus is $\widehat T = \operatorname{Hom}(Y,\mathbb C^\times)$
(as `Multiplicative Y →* ℂˣ`), embedded by `j`. Simple root homomorphisms are
`x : ι → Multiplicative ℂ →* ComplexGL n`. The transport `autDual P ψ` of torus points by an
automorphism $\psi$ is the one of `CanonicalEmbeddingSigns`.

## Transport of pinnings

- `IsPinningTransport grp P b b' j j' x x' g μ` says that $(g,\mu)$, with $(g,1) \in$ `grp` and
  $\mu$ in the Weyl group, carries the pinning $(b, j, x)$ to $(b', j', x')$: an index $a$ is
  simple for $b'$ exactly when $\mu a$ is simple for $b$,
  $j'(t) = g\, j(\widehat\mu\, t)\, g^{-1}$, and $x'_a(c) = g\, x_{\mu a}(c)\, g^{-1}$ for $a$
  simple for $b'$. This is the shape of the relation `RelatedPinnings` between the pinnings
  compared in `CanonicalEmbeddingStatement`, without its clause on the sections.
- `conj_mem`: the elements $(h,1)$ of `grp` are stable under conjugation by such a $g$.
- `isDualRootHom_conj`: if $j' = \operatorname{Int}(g) \circ j \circ \widehat\psi$, then
  $\operatorname{Int}(g) \circ u$ is a root homomorphism for $j'$ and $\psi^\vee y$ whenever $u$ is
  one for $j$ and $y$. Proof: conjugate the defining identity
  $j(t)\,u(c)\,j(t)^{-1} = u(t(y)\,c)$ by $g$, with $t$ replaced by $\widehat\psi\, t$.
- `isDualSimpleTitsElement_conj`: under the same hypothesis and $x'_a = \operatorname{Int}(g)
  \circ x_{\psi a}$, the conjugate $g m g^{-1}$ of a simple Tits element $m$ for $\psi a$ is a
  simple Tits element for $a$. The root homomorphism $u$ for $-\alpha_{\psi a}^\vee$ is
  transported by `isDualRootHom_conj`, since the coweight map $\psi^\vee$ carries
  $\alpha_{\psi a}^\vee$ to $\alpha_a^\vee$; the normalisation
  $m = x_{\psi a}(1)\,u(-1)\,x_{\psi a}(1)$ is conjugated factor by factor; and the action on the
  torus uses that $\psi^\vee$ intertwines the coreflections of $a$ and $\psi a$
  (`RootPairing.Equiv.coweightEquiv_coreflection`).
- `IsPinningTransport.symm`: $(g^{-1}, \mu^{-1})$ carries $(b', j', x')$ back to $(b, j, x)$.
- `ofIdx_indexEquiv`: the reflection of $\mu i$ is $\mu s_i \mu^{-1}$, from
  `LinearAlgebra.RootDatumEllipticDescent.reflection_conj`; `coe_list_eq_map` rewrites a coerced
  list of simple indices as a mapped list.
- `isDualTitsElement_conj`: if $(g,\mu)$ is a pinning transport and $m$ is a dual Tits element of
  $\omega$ for $(b, j, x)$, then $g m g^{-1}$ is a dual Tits element of $\mu^{-1}\omega\mu$ for
  $(b', j', x')$. Proof: a reduced word $s_{c_1}\cdots s_{c_r}$ for $\omega$ in the simple
  reflections of $b$ is carried to the word $s_{\mu^{-1}c_1}\cdots s_{\mu^{-1}c_r}$ in those of
  $b'$, whose product is $\mu^{-1}\omega\mu$ by `ofIdx_indexEquiv`; it is reduced because any
  shorter word for $\mu^{-1}\omega\mu$ is carried back by $\mu$ to a shorter word for $\omega$; and
  the simple Tits elements are transported one by one by `isDualSimpleTitsElement_conj`.

## The dual torus

- `eq_of_forall_dualPoint`: if $t(y) = t(y')$ for every $t \in \widehat T$ then $y = y'$. The
  points $x \mapsto 2^{\langle x, \cdot\rangle}$ (`TransferFactor.tensorPoint` at $2$) already
  separate: comparing absolute values gives $\langle x, y\rangle = \langle x, y'\rangle$ for all
  $x$, and the pairing is perfect.
- `autDual_injective`: an automorphism of the pairing is determined by its action
  $\widehat\psi$ on the dual torus, since its coweight map is, and automorphisms are determined
  by their coweight maps (`RootPairing.Equiv.coweightHom_injective`).
- `forall₂_simpleTits_conj` and `isDualTitsElement_conj_torus`: a product of simple Tits elements
  for $i_1, \dots, i_r$ acts on the torus as $\widehat{s_{i_1}\cdots s_{i_r}}$, so a dual Tits
  element $m$ of $\omega$ satisfies $m\, j(t)\, m^{-1} = j(\widehat\omega\, t)$. Proof by
  induction along the list.
- `section_conj_root`: let $s_0$ be the section of a dual splitting
  (`Parameter.IsDualSplitting`) of $(b, j, x)$, and suppose that $s_0(w)$ acts on the torus as
  $\widehat\tau$ for an automorphism $\tau$. Then for every simple $i$, the index $\tau i$ is
  simple and $s_0(w)\, x_i(c)\, s_0(w)^{-1} = x_{\tau i}(c)$. Proof: the splitting gives a simple
  $i'$ with $s_0(w)\, x_i\, s_0(w)^{-1} = x_{i'}$; conjugating the root-homomorphism identity of
  $x_i$ by $s_0(w)$ and comparing with that of $x_{i'}$, injectivity of $x_{i'}$ yields
  $t(\alpha^\vee_{\tau i}) = t(\alpha^\vee_{i'})$ for every $t$, hence
  $\alpha^\vee_{\tau i} = \alpha^\vee_{i'}$ by `eq_of_forall_dualPoint`, and $\tau i = i'$ by
  injectivity of the coroots.

## Conjugacy of the two embeddings

The section assumes `[Fintype ι]` and fixes a positivity predicate `pos` on the indices with
`pos (negIdx P k) ↔ ¬ pos k`.

- `mul_comm_aux` and `mul_comm_aux'` are rearrangements in a commutative group used below.
- `negSigns P pos μ` is $\prod \alpha(-1)$ over the roots with `pos α` and not `pos (μ α)`.
- `gaugeSigns P p q σ` is $\prod \alpha(-1)$ over the roots with $p(\alpha)$, not
  $p(\sigma^{-1}\alpha)$, $q(\alpha)$, $q(\sigma^{-1}\alpha)$, or with $p(\alpha)$,
  $p(\sigma^{-1}\alpha)$, not $q(\alpha)$, $q(\sigma^{-1}\alpha)$; this is the index set of
  `CoverDatum.gaugeChange` in `Langlands.Endoscopy.Cover.TitsSystem`.
- `conj_eq_of_titsSigns`: let $G$ be a group with a homomorphism $j : \widehat T \to G$ and let
  $\tau = \omega^{-1}\sigma$ preserve `pos`, $\nu = \mu\sigma\mu^{-1}\tau^{-1}$ and
  $v = \tau\mu\tau^{-1}$. Let $n(\mu), n(\omega), n(\nu), n(v), n(\mu\omega), s \in G$ with
  $n(\mu)$ and $n(\omega)$ acting on $j$ as $\widehat\mu$ and $\widehat\omega$, $s$ acting as
  $\widehat\tau$, $s\, n(\mu)\, s^{-1} = n(v)$, and the Tits product laws
  $n(\mu)\,n(\omega) = j(t(\mu,\omega))\,n(\mu\omega)$ and
  $n(\nu)\,n(v) = j(t(\nu,v))\,n(\mu\omega)$, where $t$ is `titsSigns P pos`. Then for every
  $z \in \widehat T$,
  $$j\big(\widehat\mu(z\,c)\big)\, n(\nu)\, s = h\,\big(j(z)\, n(\omega)\, s\big)\, h^{-1},
  \qquad h = n(\mu)\, j(u),$$
  with $c$ = `gaugeSigns P pos (pos ∘ μ) σ` and $u$ = `negSigns P pos μ`. Proof: the sign
  identity `autDual_gauge_mul_eq_titsSigns` gives
  $\widehat\mu(c)\,\widehat\mu(\widehat\sigma u)\,\widehat\mu(u) = t(\mu,\omega)\,t(\nu,v)$;
  since $u$ and $t(\nu,v)$ are involutions this rearranges to the torus identity
  $\widehat\mu(zc)\, t(\nu,v)\, \widehat\mu\widehat\omega\widehat\tau(u) =
  \widehat\mu(uz)\, t(\mu,\omega)$. The group identity follows by moving $n(\mu)$, $s$ and
  $n(\mu\omega)$ past torus elements with their actions, replacing $n(\nu)\,n(v)$ and
  $n(\mu)\,n(\omega)$ by the product laws, and using that $n(\mu\omega)$ acts as
  $\widehat\mu\widehat\omega$ (a consequence of the first product law).

In the application, $n(\cdot)$ are the dual Tits elements of the base $b$ and $s$ is the section of
the first pinning at a Weil element $w$, so that $j(z)\,n(\omega)\,s$ is the value of the first
canonical embedding; `isDualTitsElement_conj` identifies the Tits elements of the second pinning,
and `section_conj_root` and `isDualTitsElement_conj_torus` provide the hypotheses on $s$. The
module does not itself state the conjugacy of the two embeddings.
