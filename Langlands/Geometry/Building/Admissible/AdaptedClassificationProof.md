# Proof of the comparison of admissible embeddings

`Langlands.Geometry.Building.adaptedEmbeddingComparison` proves both clauses of
`Langlands.Geometry.Building.AdaptedEmbeddingComparisonStatement`, Kaletha–Prasad
Proposition 14.6.2.

## Equality of the two maps

The proof applies `adaptedEmbedding` (Proposition 14.6.1) to the centralizer of the
image of the split component of `G` in `H`. The composite `a_G ≫ e` is a closed split subtorus, so
`torusCentralizer_hasSmoothClosedRepresentative` supplies a representative `m : M ⟶ H` of
its centralizer and `splitTorusCentralizerReductive` makes `M` connected reductive.
Centrality of `a_G` puts the range of `e` in the centralizer functor, so
`IsRepresentedBy.factorHom` supplies the lift of `e` to `M`.

The enlarged formula of Proposition 14.6.1 computes `θ₁ x̃₂` as
`enlargedChartTranslate h φ y₀ v` in the charts from the statement. Equality of the maps
then identifies that point with `ỹ₂`. Conversely, if the computed point is `ỹ₂`, the two maps
take `x̃₂` to `ỹ₂`. Uniqueness for the second adapted pair gives `θ₁ = θ₂`.

## Adaptedness of the graph

The `apartment` field of admissibility gives an apartment map `a` over `φ` for each source
chart `g`. Taking `y₀ = a x₀`, its compatibility with translation gives
`θ (g · (v +ᵥ x₀)) = enlargedChartTranslate h φ y₀ v`. Equivariance for `g n g⁻¹`
then gives the required normalizer action on translates, and equivariance for a point
stabilizer gives `stabilizer_le`.

For the normalizer orbit condition, `ValuationBuildingData.enlargedTranslation_bijective`
realizes the displacement from `x₀` to `n · x₀` by a vector in `V(S)`. Applying the
translation formula and equivariance sends `n · x₀` to the corresponding translate of
`y₀` in the target chart.

Finally a chart through `x̃` is lifted from a chart through its reduced coordinate.
The split component factors through the maximal split torus of `G` in that chart
because it is central and is contained in the reference maximal split torus. Composing
the factor with `φ` gives a factorization of `a_G ≫ e` through the target chart torus,
which puts `θ x̃` in the required torus locus.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The proof follows Proposition 14.6.2, printed pp. 503–504 (PDF pp. 534–535).
It uses Proposition 14.6.1 (printed pp. 502–503), the adapted-pair conditions of
Definition 14.5.1 and Remark 14.5.2 (printed p. 500), and the enlarged apartment
coordinates of §4.3.4. The authors' corrections of 1 November 2024,
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`, list no
change to Chapter 14.
