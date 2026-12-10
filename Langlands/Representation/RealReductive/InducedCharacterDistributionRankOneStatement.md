# The induced character distribution in split rank at most one

`InducedCharacterDistributionRankOneStatement R` specializes
`InducedCharacterDistributionStatement R` to groups satisfying `R.HasSplitRankAtMostOne`.
For every θ-stable Cartan subalgebra \(\mathfrak h\), the rank condition bounds
\(\dim(\mathfrak h\cap\mathfrak p)-\dim\mathfrak a_G\) by one, where \(\mathfrak a_G\)
is the central split Lie algebra. The Hilbert space of the inducing representation
still ranges over the universe `w`.

For connected real points and basic data \((P,\delta,\nu)\), the conclusion applies
to a regular character function \(\Theta_\delta\) of \(\delta\) and to every smooth
test function \(f\) with the required split-central covariance and compact support
on \(^{0}G\). For any Haar measure \(\mu\) of \(^{0}G\), the product
\(f\Theta_{\mathrm{ind}}\) is \(\mu\)-integrable, and its integral is the trace
of the trace-class integrated operator of normalized induction at \(f\).

The density is `P.inducedCharacter Θδ ν`, the sum of the Levi character terms
over distinct \(MA\)-conjugacy classes divided by the square root of the absolute
ambient discriminant on the regular locus. The derivation from Knapp,
*Representation Theory of Semisimple Groups* (1986), §X.3, (10.20)–(10.26)
and Lemma 10.17, printed pp. 347–351, and the local integrability argument in
Lemma 10.20 and Proposition 10.21, printed pp. 353–354, are described in the
page for `InducedCartanCharacterReductionStatement`. The additional rank
hypothesis is the one defined in `SplitRankOne`.
