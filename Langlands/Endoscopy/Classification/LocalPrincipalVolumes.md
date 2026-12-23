# Centralizer volumes in the rational row family

`Langlands.Endoscopy.Classification.PrincipalCuts.CentralizerVolumesStatement`
concerns the rational rows of `MatchingData` transported by the two orbit
charts and saturated under changes of representatives. Every source
representative is twisted conjugate in its chart to a rational regular
point, with the discriminant of `Rational.source` at that point. Every
target representative has the analogous property for `Rational.target`.

Consider two representatives from the same side, possibly from different
rows, with identical full centralizer subgroups. On the source assume
`FullMeasures`, meaning that rational conjugation identifying the full
centralizer subgroups of two regular points preserves their Haar measures.
The points themselves need not be conjugate. On the target the hypothesis
is `Stable.TorusMeasures` for the neutral tori, using `Rational.Ordinary.full`
to identify these with the full centralizers. Each side only needs its own
hypothesis. Under that hypothesis there is a compact set in the ambient
group whose intersection with the common centralizer has equal, strictly
positive volume for the two measures.

This is an internal normalization lemma for the comparison under central
translation in Xu, *On the cuspidal support of discrete series for p-adic
quasisplit Sp(N) and SO(N)*, Appendix C, lines 2702–2738 of
`1504.08364.tex`. It supplies the compact volume clause in `Descent.Along`
once the centralizers have been identified. Existence of the requisite
measure normalizations and equality of the two centralizers are separate
questions.
