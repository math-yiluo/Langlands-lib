# Conjugation of Langlands quotient data

`TemperedLanglandsDatum.conj` and `SquareIntegrableLanglandsDatum.conj`
conjugate the block representations and retain the block shape and the real
exponents. The constructions use the two forms of Langlands data in
`LanglandsData`, with tempered blocks as in Kudla, Theorem 2.2.2, and
essentially square-integrable blocks as in Henniart, *Une caractérisation de
la correspondance de Langlands locale pour GL(n)* (2002), §2.8.

Conjugating a smooth dual functional after pullback from the conjugate carrier
preserves the norm of the matrix coefficient. With the conjugate unitary
central character this is an identity for the descended norm on the center
quotient. The proof transports the `L^(2+ε)` and `L²` conditions defining
temperedness and square-integrability. Real determinant twists commute with
conjugation, so the same real twist witnesses essential square-integrability.
Conjugating the invariant form of a unitary twist supplies the corresponding
unitary exponent data.

The tensor product and normalized induction comparison
`exists_productConjEquiv` supplies an equivariant conjugate-linear equivalence
of induced modules. The real determinant twists give the corresponding
equivalence for tempered standard modules. The two
`IsLanglandsQuotient.conj` lemmas transport the surjective intertwiner by the
conjugate-linear equivalences on its source and target. The resulting map
is complex-linear.
