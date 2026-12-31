# Normalized induction of twisted tempered traces

For a Levi chart $L$ and a twisted tempered representation $\tau$ on its
Levi, the induced representation $\sigma$ must be independent of both tests.
For each compact test $f$ on the ambient group and each Levi test $g$ equal
pointwise to the normalized constant term of $f$, the desired identity is
$$
\operatorname{tr}\sigma(f)=\operatorname{tr}\tau(g).
$$

`TraceCriterion.induction` applies `TraceCriterion.inductionReduction`.
Its first input, `normalizedExponentAnalyticTempered`, equates the normalized
Jacquet exponent condition with analytic temperedness modulo the center
of every irreducible subquotient for admissible unitarizable representations
of finite length. The reduction converts temperedness of $\tau$ into the
exponent condition on the Levi. Normalized parabolic induction preserves this
condition, and the compact picture at parameter zero embeds in that induction.
The embedding also gives finite length. A common positive definite Hermitian
form for the ordinary action and the twisting operator gives unitarizability,
so the same criterion on the ambient group gives temperedness of the
constituents of $\sigma$.

For the second input, apply `InductionTrace.inductionTrace` to the twisted
Iwasawa formula, the compact Levi entry formula and the section kernel
formula. Together they identify the trace with the diagonal integral
that gives the normalized constant term. At parameter zero the height
character is trivial, so the trace on the Levi is exactly that of $\tau$.
The construction of $\sigma$ precedes the application to $f$ and $g$.

The normalizations and character identity follow Waldspurger,
*La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.5, pp. 36–37, §5.4, p. 125 and §5.5, p. 127.
