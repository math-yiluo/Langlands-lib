# The multiplicity-one Jacquet test for the socle of a genuine block induction

This module proves one theorem,
`Langlands.KazhdanPatterson.kpInduced_exists_irreducibleSocle_of_jacquetMultiplicity_one`,
for the normalized functors of a block shape `B` of `r` on genuine
representations of a cover `σ.Extension` of `GL_r(F)` (notation as in
`KPParabolicReciprocity`).

## Statement

Let `τ` be an irreducible genuine representation of the covered block Levi, and
let `V = (kpNormalizedInduction σ D hn ε B).obj τ`. Assume

* `hfin`: `V` has finite length;
* `hnz`: `V` is nonzero;
* `hcount`: `τ` occurs with Jordan–Hölder multiplicity one in the normalized
  Jacquet module `(kpNormalizedJacquet σ D hn ε B).obj V`
  (`HasJordanHolderMultiplicity … 1`).

Then there is a genuine representation `Z` of the cover such that `Z` is the
irreducible socle of `V` (`Classification.IsIrreducibleSocle`: `Z` is
irreducible and has an injective intertwiner into `V`, and every injective
intertwiner from an irreducible representation into `V` has the same image)
and `Z` occurs in `V` with Jordan–Hölder multiplicity one.

## Proof

Since `V` is nonzero of finite length, it has an irreducible subrepresentation
`Z` (`Classification.SegmentHeadSupport.exists_irreducible_subrepresentation`).
`Z` is genuine because it embeds in the genuine `V`
(`GenuineSmoothRep.property_of_injective`). The theorem is then
`Classification.isIrreducibleSocle_of_exactImage` for the exact functor
`kpNormalizedJacquetSmoothFunctor` (`kpNormalizedJacquetSmoothFunctor_exact`)
and the test object `τ`. Its remaining hypothesis asks that `τ` be a
subquotient of the Jacquet module of every irreducible subrepresentation `X` of
`V`. Such an `X` is genuine for the same reason, and
`kpNormalizedJacquet_hasInducingQuotient` shows that `τ` is a quotient of its
Jacquet module.

## Source

Mínguez and Sécherre, Proposition 2.1, deduce from the multiplicity one of `π`
in `r_α(i_α(π))` that `i_α(π)` has a unique irreducible subrepresentation, with
multiplicity one in `i_α(π)`; Proposition 5.7(1) applies this to the products of
segment representations in §5.3. This module proves that deduction for the
genuine normalized induction of a covered block Levi, assuming finite length.
The multiplicity-one hypothesis itself is not proved here.
A. Mínguez and V. Sécherre, *Représentations banales de `GL_m(D)`*, Compositio
Math. 149 (2013), 679–704, §2.6 and Proposition 2.1, printed p. 684; §5.3,
Lemma 5.6 and Proposition 5.7, printed p. 690.
[doi:10.1112/S0010437X12000590](https://doi.org/10.1112/S0010437X12000590)
