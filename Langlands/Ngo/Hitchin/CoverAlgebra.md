# The algebra of an affine cover over an affine base

Let $p : Z \to Y$ be an affine morphism of schemes and
$b_0 : \operatorname{Spec} R \to Y$ a morphism from an affine scheme. The
pullback $Z_R = Z\times_Y \operatorname{Spec} R$ is affine
(`isAffine_coverPullback`), so it is the spectrum of the ring of its global
functions. This module records that presentation, the action of deck
transformations on it, and the resulting form of
`affineFixedPointIso` (in `Langlands/Ngo/Hitchin/AffineFixedCharacters.lean`),
which needs no further choices.

## The cover algebra

- `coverAlgebra p b₀` is the ring $\Gamma(Z_R,\mathcal O)$. It is an
  $R$-algebra through the projection $Z_R \to \operatorname{Spec} R$
  (`coverAlgebra_algebraMap`).
- `coverIso p b₀` is the isomorphism
  $\operatorname{Spec}\Gamma(Z_R,\mathcal O) \cong Z_R$ inverse to
  `Scheme.isoSpec`, and `coverMap p b₀` is its composite with the projection
  to $Z$.
- `coverIso_hom_snd` states that the projection to $\operatorname{Spec} R$
  becomes the spectrum of the algebra map; it follows from
  `Scheme.isoSpec_inv_naturality` and `Scheme.isoSpec_Spec_inv`.
- `isPullback_cover` states that
  $$
  \begin{array}{ccc}
  \operatorname{Spec}(\texttt{coverAlgebra}\ p\ b_0) & \xrightarrow{\ \texttt{coverMap}\ } & Z\\
  \downarrow & & \downarrow p\\
  \operatorname{Spec} R & \xrightarrow{\ b_0\ } & Y
  \end{array}
  $$
  is a pullback square.

## Deck transformations

Let $\sigma : G \to \operatorname{Aut}(Z/Y)$ be an action of a group by
automorphisms over $Y$.

- `coverDeck p b₀ σ g` is the automorphism $\sigma(g)\times 1$ of $Z_R$
  (`coverDeck_fst`, `coverDeck_snd`); `coverDeck_one` and `coverDeck_mul`
  state $\texttt{coverDeck}(1)=1$ and
  $\texttt{coverDeck}(gh) = \texttt{coverDeck}(g)\circ\texttt{coverDeck}(h)$.
- `coverAction p b₀ σ : G →* (coverAlgebra p b₀ →ₐ[R] coverAlgebra p b₀)`
  lets $g$ act by pullback of functions along $\texttt{coverDeck}(g^{-1})$
  (`coverAction_apply`), so that it is a homomorphism for composition of
  algebra maps.
- `coverAction_spec` states that the spectrum of the action of $g$, followed
  by `coverMap`, equals `coverMap` followed by $\sigma(g^{-1})$. This is the
  compatibility hypothesis `hρ` of `affineFixedPointIso`.

## Restriction along a map from a spectrum

Let $B'$ be an $R$-algebra and $f : \operatorname{Spec} B' \to Z$ with
$p\circ f = b_0\circ\operatorname{Spec}(R\to B')$.

- `coverLift p b₀ f hf` is the induced map
  $\operatorname{Spec} B' \to Z_R$ (`coverLift_fst`, `coverLift_snd`).
- `coverRestrict p b₀ f hf : coverAlgebra p b₀ →ₐ[R] B'` is pullback of
  global functions along `coverLift`, read in $B'$ through
  `Scheme.ΓSpecIso` (`coverRestrict_apply`).
- `coverRestrict_equivariant` takes a group homomorphism $\iota : H \to G$
  and an action $\rho'$ of $H$ on $B'$ by $R$-algebra maps with
  $\sigma(\iota(h)^{-1})\circ f = f\circ\operatorname{Spec}(\rho'(h))$. Under
  this hypothesis restriction is equivariant:
  $\texttt{coverRestrict}(\texttt{coverAction}(\iota h)\,x) =
  \rho'(h)(\texttt{coverRestrict}\,x)$. The proof shows
  $\texttt{coverDeck}(\iota(h)^{-1})\circ\texttt{coverLift} =
  \texttt{coverLift}\circ\operatorname{Spec}(\rho'(h))$ on the two pullback
  projections and then applies `ΓSpecIso_appTop`.

## The fixed group

With $E$, $D$, $b$, $e$, $\rho$ and $Q$ as in `fixedCharacters`
(`Langlands/Ngo/Hitchin/FixedCharacters.lean`) and $G$ finite,
`coverFixedPointIso p b₀ σ E D b e ρ Q` is `affineFixedPointIso` applied to
`isPullback_cover` and `coverAction_spec`. It is a natural isomorphism between
the algebra-point functor of the base change along $b_0$ of
`Q.fixedGroup (E.inducedAction σ D b ρ)` and
`FixedWeil.pointFunctor (coverAction p b₀ σ) (contragredient e ρ)`.
