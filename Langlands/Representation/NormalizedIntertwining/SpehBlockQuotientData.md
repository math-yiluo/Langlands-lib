# Quotient data for Speh blocks and their smooth duals

`SpehDatum.dual` keeps the rank and the segment length of a Speh datum and
replaces its square-integrable block by the smooth contragredient.
`dual_isDiscreteSeries` shows that the result is again a discrete-series
datum: irreducibility, unitarizability and square integrability pass to the
contragredient of an admissible representation.

`squareIntegrableLanglandsDatum` gives the square-integrable Langlands data
of a centered Speh block with discrete-series block `δ`. Its factors are the
essentially square-integrable twists `δ[exponent i]` of `δ` by the decreasing
centered exponents, the same exponents as in the tempered data. Irreducibility
and essential square integrability pass to each twist. Each exponent is
recorded with `UnitaryExponentData.shift`: the invariant positive form lives
on the factor twisted back by the negative of its exponent, which is `δ`
itself. The twisted factors carry no invariant positive form of their own when
the exponent is nonzero. The induced standard module agrees with the centered
induction by definition (`squareIntegrableLanglandsDatum_induced`).

`dual_isIrreducibleQuotient` takes as hypotheses
`LanglandsQuotientImageStatement` and a representation `S` with
`d.IsSpeh S`, the given centered Speh quotient. It shows that the smooth
contragredient of `S` is an irreducible quotient of the centered standard
module of `d.dual`. By `LanglandsQuotientImageStatement`, the value of the
longest normalized operator at the centered exponents has image isomorphic
to `S` (`exists_normalizedValue_range_equiv_speh`). This embeds `S` in the
induction in reverse order, whose exponents are the negatives of the
original exponents. Exactness of smooth duality turns the embedding into a
surjection from the contragredient of that induction onto the contragredient
of `S`. The ordinary duality isomorphism for normalized products identifies
the contragredient of the induction with the centered standard module of
the dual discrete-series block. The contragredient of `S` is irreducible
because `S` is irreducible and admissible.

These are the quotient data used to apply the pair-factor product rules
to the normalization in Mœglin and Waldspurger, *Le spectre résiduel de
GL(n)*, §I.1 and §I.11.
