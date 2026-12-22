# Comparing absolute factors on the measured quotient

The conventions are those of Langlands–Shelstad, *On the definition of transfer factors*, §§3.6–3.7, Kottwitz–Shelstad, *Foundations of twisted endoscopy*, §4.5, and their *On splitting invariants and sign conventions in endoscopic transfer*, §§5.3–5.5. For the relative MW product and transfer equation see Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.2–4. This module works with evaluations of the terms on the related pairs in the rational nonarchimedean charts. Construction of the terms from splitting invariants, root data and cohomological pairings is outside this comparison.

## Relative versus absolute normalization

Suppose $b$ has the ratios prescribed by the MW bifactor. For absolute scalar $e$ write $d^{1/2}$ for `twistUnit`, the positive square root of the absolute twist determinant. `scale` computes

$$c=\frac{e\,b(x)}{d^{1/2}\Delta_{\rm MW}(x)}.$$

`scale_pair` proves independence from the chosen match $x$ by cancelling the ratios at two pairs. `scale_one` reduces agreement to equality at one match when a match exists. If the entire locus is empty we choose $c=1$, since all rows then vanish. `coefficient_eq` proves equality up to $c$ of the zero-extended raw coefficients including $\Delta_{IV}$. Distributing the scalar through the row sum and applying the stable comparison of `RawNormalization` shows that raw matching is equivalent to $[g]=cL[f]$ on the orbital quotients. `measured_comparison` gives this equivalence with the Haar vectors. Here $L$ satisfies the simultaneous rows, the selected stable evaluations determine the stable quotient and the projected discriminant is constant on geometric classes.

## Products

`OrdinaryTerms.product` is the ordinary quasi-split product $I\,II\,III_1\,III_2$ before $IV$. `OrdinaryComparison` identifies the root term with $II$ and asks for the relative product of the other three evaluations to be the pairing term. `ordinary_ratio` multiplies these two identities and `ordinary_comparison` applies the result to the quotient. The interpretation as ordinary transfer uses the untwisted setting and ordinary characters.

For the corrected twisted convention, `PrimeTerms` identifies the root term with $II$ and the pairing term with the ratio of $(I^{\rm new}III)^{-1}$. `prime_ratio` and `prime_comparison` give the result for `Transfer.MatchesPrime` with $b'=(I^{\rm new}III)^{-1}II$ as in (5.4.1). `corrected_inverse` proves $b_D=I^{\rm new}II^{-1}III=(b')^{-1}$ as in (5.3.1). `corrected_coefficient` then compares the raw coefficients by the inverse square of the zero extension of $b'$. This leaves both $IV$ and the given scalar $e$ unchanged, including when $e$ is a Whittaker normalization.

The comparison with `Transfer.MatchesD` uses the one-datum `Transfer.ConventionsStatement` and its compatible weights as hypotheses. `renormalized_comparison` composes that change of tests with the prime comparison and gives the same quotient equation on the original tests. The transformed tests have values $a\overline f$ and $(e/\bar e)v\overline g$. The source and auxiliary characters are inverted in `MatchesD`, so the target transforms by $\lambda_1$ after this change and by $\lambda_1^{-1}$ before it.
