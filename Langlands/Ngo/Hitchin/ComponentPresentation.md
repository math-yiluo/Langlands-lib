# The normalized split cameral cover is induced from its marked component

The module `Langlands.Ngo.Hitchin.ComponentPresentation` states one proposition,
`SplitComponent.ComponentPresentationStatement`, and does not prove it.

## Setting

`A : SplitComponent X π F α hπ a t r L` is a marked component of the normalization
$\nu : Z \to \tilde X$ of the split cameral cover $\tilde X$ of a parameter $a$ over a
field $k$ (`Langlands/Ngo/Hitchin/SplitComponent.lean`). The group
$G = W \rtimes D$ acts on $Z$ by `A.τ`, and `L.2` is the stabilizer of the marked
connected component `part A.point`. For a power series point
$b_0 : \operatorname{Spec} k[[t]] \to X_k$ of the curve family, `discComponentMap A b₀`
maps the pulled back marked component into $Z$ (module
`Langlands.Ngo.Hitchin.CameralDiscFixed`).

## Statement

Assume the hypotheses of `SplitComponent.isIso_regular_of_chartMap`: $k$ perfect, the
curve smooth of relative dimension one, proper and geometrically connected, the twisted
toral map $\pi$ finite and étale over the regular open `rs`, the splitting cover $P$
finite étale, $\tilde X$ noetherian, the action `α` simply transitive over `rs`
(`SimplyTransitiveOver`), the deck sections `F` splitting (`DeckSections.IsSplitting`) and
the toral coordinate of the mark in `rs`. Assume moreover that $\pi$ is flat. Then for
every $b_0$,

`IsInducedPresentation (A.ν ≫ (splitCameralCover X P π a).hom) b₀ A.τ (discComponentMap A b₀) (discComponentMap_comp A b₀) L.2.subtype`:

finitely many representatives $s_i$ of the left cosets of `L.2` in $G$ exist such that the
translates $\tau(s_i) \circ$ `discComponentMap A b₀` present
$Z \times_{X_k} \operatorname{Spec} k[[t]]$ as the disjoint union of copies of the pulled
back marked component.

## Mathematical origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.8.1 describes $J^\flat$ on a disc
through the normalized cameral cover. The statement is the base change along $b_0$ of the
global decomposition $Z = \coprod_{g \in G/L_2} g \cdot Z_0$ of the normalization into the
translates of its marked component $Z_0$. That decomposition holds because over the
nonempty regular open of the connected curve $\tilde X$ is a $G$-torsor, so $G$ permutes
the connected components of $Z$ above it transitively, and flatness of $\pi$ makes every
component of $Z$ dominate the curve. It is the hypothesis `hc` of
`SplitComponent.discFixedPointIso`.
