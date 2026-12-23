# Direct restriction of one modification

The local terms in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, pp. 84–85, are indexed by points. The construction in
`FamilyDiscIndexed` groups the discs together before splitting a patch
into its components. This module compares that procedure with restriction
directly to each disc. The argument uses only the pseudofunctor laws and
compatible restriction isomorphisms.

Let `F` be a category-valued pseudofunctor on schemes over a base, with
pullback denoted by a star. `Restrictions F` gives objects `A(X)` and
comparisons `c(f) : f* A(Y) ≅ A(X)` for `f : X ⟶ Y`, compatible with
composition. Consider two maps `i : K ⟶ U` and `j : K ⟶ D`, and a
transition `a : i* A(U) ⟶ j* A(D)` whose composite with `c(j)` is
`c(i)`. Take maps `dₓ : Vₓ ⟶ D`, `kₓ : Wₓ ⟶ K`, `bₓ : Wₓ ⟶ Vₓ` with
`kₓ ≫ j = bₓ ≫ dₓ`.

`split_transition` shows that after applying `splitPatch`, the transition
at `x` followed by `bₓ* c(dₓ)` equals `c(kₓ ≫ i) ≫ c(bₓ)⁻¹`. The proof
composes with `c(bₓ)`, uses the composition law on the two paths round
the square, and then uses the compatibility of `a`. The version of the
composition law for a specified equal composite follows by substitution.

For an open frame `f : P ⟶ A(U)`, the same equality after precomposition
with `(kₓ ≫ i)* f` gives `splitDisc`. Its underlying isomorphism is
`c(dₓ)`. This is an isomorphism of the framed modifications, so the
comparison includes the transition over the puncture.
