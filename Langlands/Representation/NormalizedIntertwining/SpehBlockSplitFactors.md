# Pair factors of split Speh blocks

This module identifies Speh blocks with centered Speh quotients and splits the
Rankin–Selberg factors of a pair of Speh blocks along the inclusions used by Mœglin and
Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.6.3, printed p. 623:
`J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)` and `J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')`.
The Langlands quotient image of MW §I.2 (1) enters only in its strict chamber, through
`strictLanglandsQuotientImage`: the centered exponents of a Speh datum are strictly decreasing.

## Strict-chamber forms of two Speh-quotient lemmas

`exists_normalizedValue_range_equiv_speh_of_strict` and
`SpehDatum.dual_isIrreducibleQuotient_of_strict` are the Library lemmas
`exists_normalizedValue_range_equiv_speh` and `SpehDatum.dual_isIrreducibleQuotient`, with the
same proofs, except that the hypothesis `LanglandsQuotientImageStatement` is replaced by the
theorem `strictLanglandsQuotientImage`. The exponents `(ℓ - 1)/2 - j` of a Speh datum of
length `ℓ` are strictly decreasing, so the strict chamber applies. The first gives a value of
the longest normalized operator at the centered exponents whose image is isomorphic to the
Speh quotient. The second shows that the contragredient of the Speh quotient is an irreducible
quotient of the centered induced representation of the dual datum: the Speh quotient embeds
in the induced representation with ascending exponents, whose contragredient is that centered
induced representation (`twistedProductOrdinaryDual`), and the contragredient of an injection
is surjective (`contragredientMap_surjective_of_injective_of_compact_cofinal`). The private
helpers `strictAscendingInduced`, `reversedInduced_eq_strictAscending`,
`exists_strictAscendingEmbedding` and `dual_strictAscendingInduced_equiv` repeat the private
helpers of the module `SpehBlockQuotientData`.

## Speh blocks as Speh quotients

`spehBlockDatum hn δ k` is the Speh datum `(δ, k + 1)` of rank `n`; its degree is
`(k + 1) n` and `spehBlockDatum_exponent` computes its exponents `k/2 - j`.
`centeredInduced_spehBlockDatum` identifies its centered induced representation with
`induced` on the uniform shape at the real exponents `k/2 - j`
(`twistedProductInduced_eq_induced_real`).

`isSpeh_of_isIrreducibleHead`: a representation that is the irreducible head of that induced
representation is the Speh quotient of the datum (`SpehDatum.IsSpeh`). It is an irreducible
quotient, and every irreducible quotient is isomorphic to it
(`IsIrreducibleHead.nonempty_equiv_of_quotient`).

`isSpeh_of_isSpehBlock`: a representation `V` with `IsSpehBlock δ k V` is the Speh quotient
of `spehBlockDatum hn δ k`. `strictLanglandsQuotientImage` applied to the constant blocks `δ`
at the strictly decreasing exponents `k/2 - j` makes the image of the defining normalized value
the irreducible head, and `IsIrreducibleHead.of_targetEquiv` passes this to
`V`.

## Fine factors

`exists_padicRankLPolynomial_of_essentiallySquareIntegrable`: irreducible essentially
square-integrable representations of positive ranks have a Rankin–Selberg `L`-polynomial. It
applies `squareIntegrableDataLFactor` to the one-block data
`SquareIntegrableLanglandsDatum.single`.

## The generic splitting

`prod_prod_mul_prod_prod` multiplies two double products termwise.
`prod_prod_shift_split`: if, for every function `g`, the double product of `g` at the
differences `a i - b j` is the double product at `y₁ + a₁ i - b₁ j` times that at
`y₂ + a₂ i - b₂ j`, then for every `f` and `s` the double product of `f` at `s + a i - b j`
splits in the same way at `(s + y₁) + a₁ i - b₁ j` and `(s + y₂) + a₂ i - b₂ j`.

`isPairFactorSplitting_of_isSpeh`: let `S`, `S₁`, `S₂` be Speh quotients of `(δ, k + 1)`, `(δ, k₁ + 1)`, `(δ, k₂ + 1)` and `R`, `R₁`, `R₂` Speh
quotients of `(δ', k' + 1)`, `(δ', k'₁ + 1)`, `(δ', k'₂ + 1)`. If the exponent differences of
`(S, R)` are those of `(S₁, R₁)` shifted by `y₁` together with those of `(S₂, R₂)` shifted by
`y₂` (in the sense of the hypothesis of `prod_prod_shift_split`), then
`IsPairFactorSplitting S R^∨ S₁ R₁^∨ S₂ R₂^∨ y₁ y₂`.

Proof. The contragredient `R^∨` is an irreducible quotient of the centered induced
representation of the dual datum, with discrete-series block `δ'^∨`
(`SpehDatum.dual_isIrreducibleQuotient_of_strict`, `SpehDatum.dual_isDiscreteSeries`). Choose an
`L`-polynomial `P_f` and an epsilon factor `b` of the fine pair `(δ, δ'^∨)`
(`essentiallySquareIntegrable_epsilonFactorExists`). Then
`IsBlockPairLPolynomial.eval_eq_prod_of_centeredQuotients` and
`IsBlockPairEpsilonFactor.monomial_eq_prod_of_centeredQuotients` write the `L`-values and
epsilon monomials of the three pairs as products of `P_f` and of `b` over the exponent
differences, and `prod_prod_shift_split` gives the two identities. The numerator does not
vanish on a right half-plane because the `L`-polynomial is nonzero
(`IsBlockPairLPolynomial.ne_zero`, `RankinSelberg.eval_spectralPoint_ne_zero_of_ne_zero`).

## The two splittings

`prod_spehRows_split`: for `k = k₁ + k₂ + 1`, the exponents `k/2 - i` of a segment of length
`k + 1` are the exponents `k₁/2 - i` shifted by `-(k₂ + 1)/2` together with the exponents
`k₂/2 - i` shifted by `(k₁ + 1)/2`. The first `k₂ + 1` indices give the second piece and the
last `k₁ + 1` the first (`Finset.prod_range_add`).

`prod_spehColumns_split`: the exponents `(k' + 1)/2 - j` of a segment of length `k' + 2` are
the exponent `0` of a segment of length one shifted by `-(k' + 1)/2` (the last index) together
with the exponents `k'/2 - j` shifted by `1/2` (the other indices). It is written for the
differences `a - e_j`, whose shifts are the negatives.

`isPairFactorSplitting_spehLeft`: for Speh quotients `S`, `S₁`, `S₂` of `(δ, k₁ + k₂ + 2)`,
`(δ, k₁ + 1)`, `(δ, k₂ + 1)` and `R` of `(δ', k' + 1)`, the pair factors of `(S, R^∨)` split
as those of `(S₁, R^∨)` at `z - (k₂ + 1)/2` times those of `(S₂, R^∨)` at `z + (k₁ + 1)/2`
(the shifts are `spehSplitShift k₁ k₂`).

`isPairFactorSplitting_spehRight`: for Speh quotients `S` of `(δ, k + 1)` and `R`, `R₁`, `R₂`
of `(δ', k' + 2)`, `(δ', 1)`, `(δ', k' + 1)`, the pair factors of `(S, R^∨)` split as those of
`(S, R₁^∨)` at `z + (k' + 1)/2` times those of `(S, R₂^∨)` at `z - 1/2` (the shifts are the
negatives of `spehSplitShift 0 k'`).

Both follow from `isPairFactorSplitting_of_isSpeh` and the corresponding exponent splitting
after rewriting the exponents with `spehBlockDatum_exponent`.
