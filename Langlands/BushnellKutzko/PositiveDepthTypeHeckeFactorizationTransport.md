# Transport of the factorization of intertwining double cosets to `GL_n(F)`

The module `Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationTransport` reduces the
Library statement `PositiveDepthTypeHeckeFactorizationStatement`, which is phrased in
`GL_n(F)`, to the same property in `Aut_F(F^n)`, where the data `IsSimpleTypeData` live.

## Statements

Generic lemmas, for an isomorphism of groups `ι : G ≃* G'` and a subgroup `J ≤ G`, with
`ι(J) = J.map ι.toMonoidHom`:

* `mulEquiv_mem_doubleCoset_iff`: `ι g ∈ ι(J) {ι a} ι(J) ↔ g ∈ J {a} J`;
* `mulEquiv_mem_tripleCoset_iff`: `ι g ∈ ι(J) {ι a} ι(J) {ι s} ι(J) ↔ g ∈ J {a} J {s} J`;
* `map_conj_map_mulEquiv_eq_iff`: `ι p` normalizes `ι(J)` (in the form
  `ι(J).map (MulAut.conj (ι p)).toMonoidHom = ι(J)`) if and only if `p` normalizes `J`;
* `exists_factorization_of_mulEquiv`: let `I, C ⊆ G` and `I', C' ⊆ G'` with
  `ι x ∈ I' ↔ x ∈ I` and `ι x ∈ C' ↔ x ∈ C`. Suppose there are `p' ∈ C' ∩ I'` normalizing
  `ι(J)` and a list `s'₁, …, s'_k` of elements of `C' ∩ I'` such that every `s'ᵢ` is an
  involution with `ι(J) s'ᵢ ι(J) s'ᵢ ι(J) ∩ I' ⊆ ι(J) ∪ ι(J) s'ᵢ ι(J)`,
  `ι y ∈ ι(J) p' s'₁ ⋯ s'_k ι(J)`, and
  `ι(J) (p' s'₁ ⋯ s'_j) ι(J) s'_{j+1} ι(J) ∩ I' ⊆ ι(J) (p' s'₁ ⋯ s'_{j+1}) ι(J)` for
  `0 ≤ j < k`. Then `y` has the same kind of factorization in `G` with respect to `J`, `I`
  and `C`.

The main theorem `positiveDepthTypeHeckeFactorization_of_aut` takes as hypothesis the
factorization in `Aut_F(F^n)`: for every nonarchimedean local field `F`, `n > 0`, every pair
`(J, ρ)` with `J ≤ Aut_F(F^n)` and `ρ` a complex representation of `J` on a space in the
universe of the statement, with `IsSimpleTypeData ψF S q e ρ`, and every
`y ∈ B_β^× = centralizerUnitGroup S.b` intertwining `ρ`, there are `p` and a list `l` with
the properties of `PositiveDepthTypeHeckeFactorizationStatement`, read in `Aut_F(F^n)` with
the subgroup `J`. It concludes `PositiveDepthTypeHeckeFactorizationStatement.{uF, uρ}`.

## Source

The factorization property is a group-theoretic counterpart of results of C. J. Bushnell and
P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993),
`bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73` (PDF page = printed page
+ 12). The double coset form `J W̃(𝔅) J` of the intertwining is Proposition (5.5.11), printed
p. 185. Lemma (5.6.11), printed pp. 191–193, is a statement about convolutions of Hecke
operators: the operator `Ψ[w]` attached to `w ∈ W̃(𝔅)` has support `J w J`. For a reduced
decomposition `w = w' s` its proof shows that the convolution `Ψ[w'] * Ψ[s]` has support in
`J w J`. On printed p. 192 it passes to the auxiliary representation of `U(𝔅) J¹_M` of
(5.5.12)–(5.5.13), uses (1.6.1) to intersect the support with `B^×`, and then uses the
pointwise equality `U(𝔅) w' U(𝔅) s U(𝔅) = U(𝔅) w U(𝔅)` of (5.6.12), which reduces to the
Tits-system property `w' U(𝔅) s ⊆ U(𝔅) w U(𝔅)` of (5.6.13). The source does not state the
inclusion used in the Library statement, that every element of `J w' J s J` intertwining the
simple type lies in `J w J`. That group-theoretic assertion is the hypothesis of
`positiveDepthTypeHeckeFactorization_of_aut`, supplied in `Aut_F(V)` by
`simpleTypeData_exists_factorization` (module `SimpleTypeFactorization`) through a separate
argument with lattices. This module only changes the ambient group.

## Proof

For the generic lemmas, `ι(J)` as a set is the image `ι '' J` (`Subgroup.coe_map`),
`{ι a} = ι '' {a}`, and the image of a pointwise product is the product of the images
(`Set.image_mul`), so the coset sets of `G'` are the images of those of `G`; injectivity of `ι`
gives the equivalences. For the normalizer, `ι(J).map (conj (ι p)) = (J.map (conj p)).map ι`,
and `Subgroup.map` along an injective homomorphism is injective.

In `exists_factorization_of_mulEquiv`, write `p' = ι p` and the list as `l.map ι`
(surjectivity of `ι`). Then `ι p * (l.map ι).prod = ι (p * l.prod)` (`map_list_prod`),
`(l.map ι).take j = (l.take j).map ι` and `(l.map ι)[j] = ι l[j]`, and each clause transports
by the generic lemmas, injectivity of `ι` for `s * s = 1`, and `Subgroup.mem_map_iff_mem` for
membership in `J`.

For the main theorem, `ι = Matrix.GeneralLinearGroup.toLin : GL_n(F) ≃* Aut_F(F^n)` carries `J`
onto `glSubgroupToAut J`, and `glRepresentationToAut ρ` composed with
`glSubgroupToAutEquiv J` is `ρ.representation`. The Library theorem
`selfIntertwines_comp_mulEquiv_iff` gives `ι x ∈ I(glRepresentationToAut ρ) ↔
x ∈ I(ρ.representation)`, the centralizer condition of the statement is already phrased
through `toLin`, and `exists_factorization_of_mulEquiv` turns the hypothesis, applied to
`glRepresentationToAut ρ` and `ι y`, into the conclusion.
