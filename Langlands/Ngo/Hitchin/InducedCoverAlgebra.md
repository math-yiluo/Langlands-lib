# Induced cover algebras from coproduct decompositions

`FixedWeil.inducedIso` (in `Langlands/GroupScheme/FixedWeil/InducedCover.lean`)
compares the fixed Weil point functors of an algebra $B$ with a $G$-action and
of an algebra $B'$ with an action of a subgroup $H$, when $B$ is induced from
$B'$: the values $b \mapsto \pi(\rho(s_i)^{-1} b)$ at coset representatives
$s_i$ identify $B$ with $\prod_i B'$ (`FixedWeil.IsInducedCover`). This module
derives that condition for the cover algebras of
`Langlands/Ngo/Hitchin/CoverAlgebra.lean` from a decomposition of schemes.

## Global functions on a finite coproduct

`sections_bijective_of_isIso_desc` takes an affine scheme $X$, a finite index
type $I$ and maps $l_i : \operatorname{Spec} B' \to X$ whose induced map
$\coprod_i \operatorname{Spec} B' \to X$ is an isomorphism. It states that
$$
\Gamma(X,\mathcal O) \to \prod_{i\in I} B', \qquad
x \mapsto \bigl(l_i^*(x)\bigr)_i
$$
is bijective, where $l_i^*(x)$ is read in $B'$ through `Scheme.ΓSpecIso`. The
proof uses Mathlib's isomorphism
`sigmaSpec : ∐ Spec B' ⟶ Spec (∏ B')` for finite $I$: the map
$\operatorname{Spec}(\prod_i B') \cong \coprod_i \operatorname{Spec} B' \cong
X \cong \operatorname{Spec}\Gamma(X,\mathcal O)$ is the spectrum of a ring map
$\psi$, bijective by `isIso_SpecMap_iff`. Its $i$-th component is $l_i^*$, by
`ι_sigmaSpec`, `Scheme.isoSpec_hom_naturality` and injectivity of
`Spec.map`.

## Cover algebras

Let $p : Z \to Y$ be affine, $b_0 : \operatorname{Spec} R \to Y$,
$\sigma : G \to \operatorname{Aut}(Z/Y)$, $B'$ an $R$-algebra and
$f : \operatorname{Spec} B' \to Z$ with $p\circ f = b_0\circ\operatorname{Spec}(R\to B')$.

- `translate_comp` states that each translate $\sigma(g)\circ f$ satisfies
  the same compatibility, and `coverLift_comp_deck` that
  $\texttt{coverDeck}(g)\circ\texttt{coverLift}(f) =
  \texttt{coverLift}(\sigma(g)\circ f)$.
- `isInducedCover_of_isIso_desc` takes $s : I \to G$ with $I$ finite such
  that the maps $\texttt{coverLift}(\sigma(s_i)\circ f)$ present
  $Z\times_Y\operatorname{Spec} R$ as $\coprod_i \operatorname{Spec} B'$. It
  states
  `FixedWeil.IsInducedCover (coverAction p b₀ σ) (coverRestrict p b₀ f hf) s`.
  Since `coverAction` lets $s_i^{-1}$ act through
  $\texttt{coverDeck}(s_i)$, the map in the induced cover condition is the map
  of `sections_bijective_of_isIso_desc` for these lifts.
- `coverInducedIso` combines this with `coverRestrict_equivariant`. Let
  $\iota : H \to G$ and $\rho'$ an action of $H$ on $B'$ with
  $\sigma(\iota(h)^{-1})\circ f = f\circ\operatorname{Spec}(\rho'(h))$, and
  let every $g \in G$ have the form $s_i\,\iota(h)$. For a representation
  $\tau$ of $G$ on a lattice $X$, `coverInducedIso` is then the natural
  isomorphism `FixedWeil.inducedIso` between
  `FixedWeil.pointFunctor (coverAction p b₀ σ) τ` and
  `FixedWeil.pointFunctor ρ' (τ.comp ι)`.
