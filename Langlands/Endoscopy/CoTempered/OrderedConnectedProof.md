# Matching inductions and reflections by the rational Aubert action

`orderedConnected` proves [OrderedConnectedStatement](OrderedConnected.md).
It uses the given label-preserving equivalence of residual occurrences for
both parts of [MatchedInductions](SwapRealization.md). The comparison of
whole inductions uses `FullAction`. When `p.t = 1`, the reflection
comparison uses the ordinary case of `AubertModel`.

## Whole inductions

Let $D$ be the rational Aubert action on finite-length representations of
the connected group. In `action`, equality of the two duals on irreducible
labels lets us use the model isomorphisms of `RationalRealization.fullAction`
for the specified packet duality. The functor is the same for every
residual occurrence.

Fix such an occurrence $d$. Pull back its tempered induction along the
group isomorphism given by equality of the two catalog indices. Call this
pullback $W$ and the corresponding co-tempered induction $V$. The lemma
`changeGroup` identifies the value of `FullAction.along` with the underlying
smooth representation of $D(W)$. After substitution of the equal indices,
the pullback is along the identity and the isomorphism is reflexivity.

Write $I$ and $J^-$ for induction and opposite induction on the common
Levi model supplied by `Comparisons`, and $D_L$ for its Aubert action.
The model gives $b:W\simeq I(Y)$ and $\mu:V\simeq J^-(\tau)$. The composite

$$
\alpha : D(W) \xrightarrow{D(b)} D(I(Y))
   \simeq J^-(D_L(Y)) \simeq J^-(\tau)
$$

uses the natural comparison with opposite induction and the chosen Levi
dual isomorphism. Thus `Models.total` is $\iota=\mu^{-1}\circ\alpha$.
Composing `changeGroup` with the underlying isomorphism of $\iota$ gives
the representation equivalence required by `FullAction.Induces` at $d$.

## The single-block reflection

The extension data in `Models.Regular` give the coefficients for
[ordinary induction](OrdinaryInduction.md). With the same $\iota$, their
target isomorphism is

$$
\alpha\circ\iota^{-1}=\alpha\circ\alpha^{-1}\circ\mu=\mu.
$$

The lemma `target` proves this cancellation. Consequently the given
deformation after removing the two induced extensions compares exactly
the maps required by `OrdinaryInduction.Coefficients.Regular`.

`actionFaithful` uses the assumed functorial involutivity to make $D$
faithful. For the tempered reflection, `selfMap_bijective` applies the
unit, naturality, composition and extension multiplicativity laws from
`PacketCoordinates.Normalized` to `q.flipAll`. Pullback leaves its
underlying linear map unchanged. The lemma `reflection` applies the
whole-group clause of `OrdinaryInductionStatement` with this bijectivity,
the two nonvanishing conditions and the deformation. Finally,
`reflectionMaps` gives descent and an ordinary comparison for the original
co-tempered self-intertwiner and the pulled-back tempered self-intertwiner.
The inducing models and the deformation are hypotheses of this reduction.
