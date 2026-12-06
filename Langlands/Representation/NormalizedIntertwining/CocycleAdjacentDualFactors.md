# The dual L-polynomial of an adjacent pair

The Rankin–Selberg gamma expression of `π × σ̃` uses the reflected
L-factor of `π̃ × σ̃̃` with the inverse additive character. The
Langlands pair convention is that of Jacquet, Piatetski-Shapiro and
Shalika, *Rankin–Selberg Convolutions*, §9.4. The proof uses the smooth
bidual isomorphism for admissible `σ` and transports the irreducible
quotient maps for its Langlands data. Symmetry and additive character
change for the L-polynomials of the standard modules then identify the
dual L-polynomial with the L-polynomial of `σ × π̃`.

The evaluation lemma substitutes this identification in the rational
gamma expression. Uniqueness identifies the resulting expression
with any certified gamma factor of `π × σ̃`. Evaluation and
multiplication by the nonzero reflected polynomial give the cleared
formula.

`exists_blockPairGammaFactor_of_factors` starts with certified pair
L-polynomials in both directions and the forward epsilon factor. It
constructs the forward gamma factor with `langlandsPairGammaUnit` and
gives its cleared evaluation formula. The block predicate specializes
to `IsLanglandsPairGammaFactor` at positive ranks.
