# The normalized fixed torus on a completed disc

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8.1, the finite
type Néron model $J^\flat$ of the regular centralizer is the group of fixed
points of the normalized cameral cover. On a completed disc it becomes the
local normalized group, the fixed Weil restriction of the character lattice
along the normalized cameral algebra. This module takes
$J^\flat$ = `Q.fixedGroup (A.fixedAction δ E U b)`, for a marked split
cameral component `A` as in `Langlands/Ngo/Hitchin/ComponentFixedNorm.lean`.
It identifies the algebra points of its base change along a map
$b_0 : \operatorname{Spec} k[[t]] \to X_k$ with
`FixedWeil.pointFunctor (Local.normalizedAction γ) (Local.characterAction R)`.
Two decompositions of the pulled back normalization are hypotheses.

## Lattices

- `contragredient_comp`: restricting `contragredient e ρ` along a
  homomorphism $\iota$ gives `contragredient e (ρ.comp ι)`.
- `contragredient_cameral_inl`: on the Weyl group, the contragredient of
  `cameralRepresentation δ` along `R.toPerfPair` is
  `Local.characterAction R`, i.e. $w \mapsto w_*$ on characters. For
  $q = (w,1)$, `cameralRepresentation_dual` gives
  $\langle \chi, \rho(q^{-1}) n\rangle = \langle w_*\chi, n\rangle$, because
  `weylLift δ (inl w)` is $w$.

## Induced presentations

Let $p : Z \to Y$ be affine, $b_0 : \operatorname{Spec} R \to Y$,
$\sigma : G \to \operatorname{Aut}(Z/Y)$, and $f : \operatorname{Spec} B' \to Z$
over $b_0$, with $H \to G$ via $\iota$.

- `IsInducedPresentation p b₀ σ f hf ι` is the condition below. There are a
  finite type $I$ and $s : I \to G$ with every $g$ of the form
  $s_i\,\iota(h)$. The lifts of the translates $\sigma(s_i)\circ f$ also
  present $Z\times_Y \operatorname{Spec} R$ as $\coprod_i \operatorname{Spec} B'$
  (an isomorphism `Sigma.desc`).
- `inducedPresentationIso` chooses such data and applies `coverInducedIso`
  from `Langlands/Ngo/Hitchin/InducedCoverAlgebra.lean`. If $\rho'$ is an
  action of $H$ on $B'$ with
  $\sigma(\iota(h)^{-1})\circ f = f\circ \operatorname{Spec}\rho'(h)$, the result
  is an isomorphism from `FixedWeil.pointFunctor (coverAction p b₀ σ) τ` to
  `FixedWeil.pointFunctor ρ' (τ.comp ι)`.

## The disc isomorphism

Let `A : SplitComponent X π F α hπ a t r L`. Here $Z_A$ is the normalization
of the split cameral cover in `A`, with the action `A.τ` of $W\rtimes D$, and
`part A.point` is the marked component with the action `A.deck` of the
stabilizer $L_2$. Let $b_0 : \operatorname{Spec} k[[t]] \to X_k$.

- `discComponentMap A b₀` is the spectrum of the cover algebra of the marked
  component over $b_0$, mapped to $Z_A$ by `coverMap` and the component
  inclusion. `discComponentMap_comp` states that it lies over $b_0$.
  `discComponentMap_deck` states the equivariance
  $\tau(g^{-1})\circ \iota_A = \iota_A\circ\operatorname{Spec}(\texttt{coverAction}\,g)$
  for $g\in L_2$, from `coverAction_spec` and
  `ComponentDeck.overAction_inclusion`.
- `baseChange_fixedGroup` states that the group scheme underlying the base
  change of $J^\flat$ along $b_0$ is `affineFixedGroup b₀ A.deck E U b ρ Q`
  (by definition).
- `discFixedPointIso` takes an arc $\gamma$ and a map
  $f : \operatorname{Spec}\widetilde{N}_\gamma \to Z_A$ over $b_0$, where
  $\widetilde N_\gamma$ = `Local.normalizedCameral γ`. It requires
  $\tau((w,1)^{-1})\circ f = f\circ\operatorname{Spec}(\texttt{normalizedAction}\,\gamma\,w)$
  and two hypotheses:
  - `hc`: the pullback of $Z_A$ to $\operatorname{Spec} k[[t]]$ is induced
    from `discComponentMap A b₀` along $L_2 \subseteq W\rtimes D$;
  - `hn`: it is induced from $f$ along $W \subseteq W\rtimes D$.

  The result is an isomorphism between the algebra point functor of the base
  change of $J^\flat$ along $b_0$ and
  `FixedWeil.pointFunctor (Local.normalizedAction γ) (Local.characterAction R)`.
  It composes four isomorphisms. `coverFixedPointIso` (in
  `Langlands/Ngo/Hitchin/CoverAlgebra.lean`) gives the fixed Weil functor of the
  component's cover algebra with `contragredient R.toPerfPair ρ`, where
  $\rho$ is the cameral representation restricted to $L_2$. The inverse of
  `inducedPresentationIso` for `hc` passes to the cover algebra of $Z_A$ with
  the contragredient for all of $W\rtimes D$. `inducedPresentationIso` for
  `hn` passes to $\widetilde N_\gamma$. Finally `contragredient_comp` and
  `contragredient_cameral_inl` match the lattice actions.

The hypotheses `hc` and `hn` are geometric. `hc` says that over the disc
$Z_A$ is the disjoint union of the translates of the marked component by
representatives of the cosets of $L_2$. `hn` says that over the disc $Z_A$ is a disjoint union of copies of
the normalized cameral disc, one for each element of $D$; compare
`lift_completed_cameral` in `Langlands/Ngo/Hitchin/FramedDiscSum.lean`.
