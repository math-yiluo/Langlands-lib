# Exhaustion by genuine multisegment heads

`IsQuotientOfLengthOneCosocleProduct ω X` means that `X` is a quotient of
a product at `ω` of the heads of a multisegment ordering whose segments
each have one position. The ordering has the same degree as `X`.

In the Hilbert-pairing Kazhdan–Patterson family, a positive-rank genuine
irreducible `X` with scalar central character `ω` satisfies this predicate
under the segment socle and head, associativity, and one-block product
statements. The proof uses the cuspidal support embedding to establish
admissibility. The contragredient of `X` is then irreducible and has
central character `ω⁻¹`. Apply the one-position segment embedding to
that representation.

The segment socles in the embedding are also segment heads. In fact,
the ascending induction for a one-position segment is a one-block
product of its sole cuspidal member. It is weakly equivalent to that
member, hence irreducible. Its irreducible socle is isomorphic to the
induction and so realizes the head of the same induction. Dualizing the
resulting head product preserves the head product condition for the
contragredient segments. The dual of the embedding surjects onto the
bidual of `X`, which identifies with `X` by admissibility.

`kpLanglandsHeadExhausts_hilbertFamily` uses quotient ordering to realize
`X` as a quotient of a precedence-ordered head product at `ω`. The head
of that product is irreducible, so its realization transfers to `X`.
Compatibility of `ω` follows from the tensor product specifying the
head product. This yields `KPRealizationExhausts` for `IsLanglandsHead`
in positive rank. In addition to the assumptions for the initial
quotient, the theorem uses the irreducible-product commutation,
two-segment, constituent factor, unlinked irreducibility, and
multiplicity-one statements.

The construction uses the cuspidal support and product results of
Kaplan, Lapid and Zou, Proposition 5.2, Lemma 5.8, and Proposition 7.4,
to obtain the head exhaustion part of Theorem 7.5. [Kaplan–Lapid–Zou,
*Classification of irreducible representations of metaplectic covers
of the general linear group over a non-archimedean local field*](https://doi.org/10.1090/ert/659)
