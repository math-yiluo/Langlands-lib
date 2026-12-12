# Restriction of unramified principal series to a Levi subgroup

This module carries out, for arbitrary `PrincipalSeries.BorelData`, the restriction step in
Labesse's proof of Proposition 8 (J.-P. Labesse, *Fonctions élémentaires et lemme fondamental
pour le changement de base stable*, Duke Math. J. 61 (1990), pp. 525–526). Labesse uses
Frobenius reciprocity for the standard parabolic `P = M N` whose Levi `M` is that of `|χ|`. Here
the corresponding map is restriction of functions from `G` to `M`, and the conclusion is reached
by counting Jacquet weights. The main result is `BorelEmbedding.exists_sphericalLabels`, which
gives the input `SphericalLabelsContainAbsoluteStabilizer` of
[SimilitudeSeparationReduction](SimilitudeSeparationReduction.md) for one inducing character.
Nothing specific to similitude groups is used: `L` and `G` are nonarchimedean, locally compact
topological groups with Borel data as in [SimilitudePrincipalSeries](SimilitudePrincipalSeries.md).
All declarations are in the namespace `Langlands.BaseChange.Unitary.PrincipalSeries.BorelData`.

## Embeddings of Borel data

`BorelEmbedding BL B` (for Borel data `BL` on `L` and `B` on `G`) consists of a continuous
homomorphism `hom : L →* G`, an isomorphism `torusEquiv` of the torus of `L` onto the torus of
`G` given by `hom` (`torusEquiv_apply`), and the facts that `hom` maps the unipotent radical
into the unipotent radical (`map_unipotent`) and the level into the level (`map_level`).
`restrictEmbedding B H hH hM` is the inclusion of a closed subgroup `H` containing the torus,
with the Borel data `B.restrict H hH hM`. Embeddings are needed in this generality because the
ambient group may itself be a Levi subgroup, with a smaller Levi subgroup embedded in it.

The embedding maps the normalizer of the torus of `L` into the normalizer of the torus of `G`
(`normalizerHom`) and so induces `weylMap : BL.W →* B.W` between the relative Weyl groups. It is
injective (`weylMap_injective`): an element of `L` acting trivially on the image torus acts
trivially on the torus of `L`, since `hom` is injective on the torus. `torusEquiv_torusAction`
says that `torusEquiv` intertwines the Weyl actions.

## Restriction of functions

`halfModulusRatio` is the character `t ↦ δ_B^{1/2}(t) / δ_{BL}^{1/2}(t)` of the torus of `L`
(half modulus of `G` transported by `torusEquiv`, divided by the half modulus of `L`).
`character χ` is the unramified character `t ↦ χ(t) · δ_B^{1/2}(t) / δ_{BL}^{1/2}(t)`. For a
standard Levi subgroup `M` of `P = M N` the ratio is `δ_P^{1/2}`, and `I_G(χ) → I_M(χ δ_P^{1/2})`
is the map of Frobenius reciprocity.

`restrictFunction χ f` is the pullback `x ↦ f(hom x)`, a vector of `I_L(character χ)`: the
covariance under `U_L M_L` follows from that of `f` and the definition of `character χ`, and
smoothness from the comap of an open subgroup fixing `f`. `restrictIntertwining χ` is the
resulting intertwining map from the representation `I_G(χ) ∘ hom` of `L` to `I_L(character χ)`.
`principalSeries_ext` from `PrincipalSeriesInflation` says that two vectors of a principal series with the same values are equal.
`restrictIntertwining_mul` says that translation by `hom a * n` acts on pullbacks as translation
by `a` if every conjugate `hom x * n * (hom x)⁻¹` lies in the unipotent radical of `G`.

## Jacquet modules

`UnipotentDecomposition` is the property that every element of the unipotent radical of `G` is a
product `hom a * n` with `a` in the unipotent radical of `L` and all conjugates of `n` by the image
of `L` in the unipotent radical of `G`. For a standard Levi subgroup `M` of `P = M N` this is
`U = (U ∩ M) N` with `N` normalized by `M`.

Under this property, `jacquetRestrict hdec χ j` is, for an intertwiner `j : V → I_G(χ)`, the map of
Jacquet modules (`Jacquet.Localization.lift`) from the Jacquet module of `V` to the Jacquet module
of `I_L(character χ)` induced by `restrictIntertwining χ ∘ j`. It is equivariant for the torus,
the torus of `L` acting through `torusEquiv.symm`. `jacquetRestrict_surjective`: if
`I_L(character χ)` is irreducible and some `j v` does not vanish at `1`, the map is surjective,
since its source then maps onto `I_L(character χ)` before passing to coinvariants.

## Counting Jacquet weights

`Langlands.HasCharacterFactors.trace_eq_sum`: the trace of a group element on a representation
with character factors indexed by a finite set is the sum of the character values.

`jacquetWeight B χ w` is the complex character `δ_B^{1/2} · χ^w` of the torus of `G`, the
Jacquet character with Weyl label `w` (`B.HasWeylWeights`). `BorelEmbedding.weight_apply`: if
`halfModulusRatio` is invariant under the Weyl group of `L` (hypothesis `hratio`), the Jacquet
character of `I_L(character χ)` with label `w`, transported by `torusEquiv`, is
`jacquetWeight B χ (weylMap w)`. For a standard Levi subgroup the ratio `δ_P^{1/2}` is the
restriction of a character of `M`, which gives this invariance.

`BorelEmbedding.card_filter_le`: assume `hratio`, that `I_L(character χ)` is irreducible and has
Jacquet weights labelled by all of `BL.W` (`hJacL`), an intertwiner `j : V → I_G(χ)` with some
`j v` not vanishing at `1`, and Jacquet weights of `V` labelled by a finite set `S`. Then for every
character `η`, the number of `w ∈ BL.W` with `jacquetWeight B χ (weylMap w) = η` is at most the
number of labels in `S` with weight `η`. Proof: the surjection `jacquetRestrict` gives
`HasCharacterFactors` of the Jacquet module of `I_L(character χ)` with a subset `S'` of `S`
(`HasCharacterFactors.of_surjective`); comparing traces with the full labelling of
`I_L(character χ)` and Dedekind independence (`Langlands.card_filter_eq_add_of_sum_eq`) shows
that `S'` and the image of `weylMap` contain each weight equally often.

`BorelEmbedding.absoluteStabilizer_subset`: under the same hypotheses, if moreover the absolute
stabilizer of `χ` (the Weyl elements `w` with `|χ^w| = |χ|`) lies in the image of `weylMap`
(`hrange`), then it is contained in `S`. For `w` in the absolute stabilizer with weight `η`, every
label of `S` with weight `η` lies in the absolute stabilizer, hence in the image of `weylMap`;
by `card_filter_le` the labels of `S` with weight `η` are exactly the images with weight `η`,
among them `w`.

`eval_one_ne_zero_of_mem_fixedVectors`: if every `g ∈ G` satisfies `g k ∈ P` for some `k` in the
level (an Iwasawa decomposition, `hIw`), a nonzero vector of a principal series fixed by the
level does not vanish at `1`.

`BorelEmbedding.exists_sphericalLabels`: assume that `W` is finite, that the unipotent radical
of `G` is a union of compact subgroups (`hU`), `hIw`, `hdec`, `hratio`, that `I_G(χ)` has Jacquet
weights labelled by all of `W` (`hJ`), that `I_L(character χ)` is irreducible with Jacquet
weights labelled by all of `BL.W`, and `hrange`. Then every spherical constituent `V` of `I_G(χ)`
that is a subrepresentation has a finite set of Weyl labels containing the absolute stabilizer of
`χ`. The labels come from `hasWeylWeights_of_isSubquotient`; a nonzero vector of `V` fixed by the
level maps to a level-fixed vector of `I_G(χ)` not vanishing at `1`, and
`absoluteStabilizer_subset` applies.

## Irreducibility under twisting

`Representation.isIrreducible_of_linearEquiv_smul`: a linear isomorphism `T` with
`T (ρ g v) = c g • σ g (T v)` carries irreducibility of `ρ` to `σ`, since it induces a bijection of
subrepresentations preserving `⊥` and `⊤`.

For a character `ν : L →* ℂˣ` trivial on the unipotent radical and on the level, and unramified
characters with `χ₂ = χ₁ ν` on the torus, `twistFunction` multiplies a function by `ν`, and
`twistEquiv` is the resulting linear isomorphism `I_L(χ₁) ≃ I_L(χ₂)` with inverse the twist by
`ν⁻¹`. It intertwines the representations up to the scalars `ν(g)⁻¹`, so
`principalSeries_isIrreducible_of_twist` transfers irreducibility from `I_L(χ₁)` to `I_L(χ₂)`.
`principalSeries_isIrreducible_of_unitary`: if every unitary principal series of `L` is
irreducible (`hunit`) and `|χ| = |ν|` on the torus, then `I_L(χ)` is irreducible, as the twist by
`ν` of `I_L(χ ν⁻¹)` with `χ ν⁻¹` unitary. This is Labesse's use of the irreducibility of unitary
induction in the Levi subgroup of `|χ|`, where `ν` is a product of powers of absolute values of
characters of that Levi subgroup.
