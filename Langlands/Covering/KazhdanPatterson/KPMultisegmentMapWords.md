# Segment words along nonzero maps of products

For an enumeration `d` of genuine cuspidal segments, `d.segmentWords` lists, for
each segment, the weak classes of its members in increasing member index, and
`d.headSegmentWords` lists them in decreasing member index. The mixed-rank word
recognition results compare these words for two products with a common
irreducible subrepresentation. This module derives the same comparison from an
arbitrary nonzero map between the two products.

## Main results

`KPMultisegmentOrdering.segmentWords_interleave_of_ne_zero_map` takes two
enumerations `d` and `d'` of the same positive degree `r` and products
`d.IsSocleProduct ω P` and `d'.IsSocleProduct ω' P'` of segment socles. If some
morphism `f : P'.obj ⟶ P.obj` is nonzero, then

```
IsWordInterleaving d'.segmentWords d.segmentWords.flatten,
```

that is, the concatenated segment words of `d` interleave the segment words of
`d'`. `KPMultisegmentOrdering.headSegmentWords_interleave_of_ne_zero_map` is the
same statement for products `IsCosocleProduct` of segment heads and the decreasing
words `headSegmentWords`. It also assumes `KPHeadIsReversedSocle`, which says that
the head of a segment is the socle of the reversed segment.

Both theorems assume the hypotheses of mixed-rank word recognition:
`KPTensorFactorsFor` (the factors of a metaplectic tensor product are determined
up to weak equivalence), skew-symmetry of the pairing `H`, the description of
its radical as the `n`-th powers, the torus formula for the cocycle, and block
comparisons `hmap` whose cochains are trivial.

## Proof

`exists_refinedJacquetConjugate_of_ne_zero_map` is the representation-theoretic
step. The source `P'` is the normalized induction of an irreducible genuine
representation `A` of the standard Levi subgroup of shape `B`. The target `P`
embeds in an induction from an irreducible quasicuspidal representation `τ` of
the standard Levi subgroup of shape `C`. The nonzero map composed with that
embedding is a nonzero map from the induction of `A`.
`exists_refinedJacquet_conjugate_of_induced_map` then conjugates `τ`, by a lift
of a minimal representative, to an irreducible quasicuspidal representation of
the Levi subgroup of a refinement of `B`. The refinement may be trivial, in which
case that Levi subgroup is the one of shape `B`. The refined Jacquet module of
`A` has a nonzero map to this conjugate (`HasKPRefinedJacquetConjugate`).

For socle products, `exists_injective_kpLeviInduction_of_isSocleProduct` embeds
`P` in the induction from the metaplectic tensor product `τ` of the cuspidal
members of `d`. The source `P'` is induced from the tensor product `A` of the
segment socles of `d'`. Each letter of a refined Jacquet word of `A` is a member
weak class of a segment of `d'`
(`weakClass_eq_memberWeakClass_of_refinedJacquet`), and each segment socle has
the weak cuspidal rank of its segment. `isWordInterleaving_of_refinedJacquetConjugate`
turns the refined Jacquet conjugate into an interleaving of the segment words of
`d'` onto the cuspidal word of `d`. `cuspidalWord_eq_flatten` identifies the
cuspidal word of `d` with the concatenation of its segment words.

For cosocle products the embedding is
`exists_injective_kpLeviInduction_of_isCosocleProduct`, the letters are member
classes taken in decreasing index
(`weakClass_eq_memberWeakClass_of_refinedJacquet_head`), and irreducibility and
weak cuspidal rank of a segment head come from the socle of the reversed segment.
`headCuspidalWord_eq_flatten` identifies the decreasing cuspidal word of `d` with
the concatenation of its decreasing segment words.

For uniqueness in Theorem 7.5 (p. 1084), Kaplan, Lapid and Zou, *Classification
of irreducible representations of metaplectic covers of the general linear group
over a non-archimedean local field*, Represent. Theory 27 (2023), 1041–1087, refer
to Mínguez and Sécherre, §§5.5–5.6. The Lean development encodes the comparison
of Jacquet constituents used there by word interleaving.
[Kaplan–Lapid–Zou](https://doi.org/10.1090/ert/659),
[Mínguez–Sécherre](https://doi.org/10.1112/S0010437X12000590)
