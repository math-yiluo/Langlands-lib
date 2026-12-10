# Square integrability from a strict Cartan exponent

`CartanXiBoundMemLpTwoStatement` concerns a function on the zero group of an inner-type real reductive group, with an Iwasawa datum and positive root basis. On the Cartan decomposition write \(g=k_1\exp(H)k_2\) with \(H\) in the closed positive chamber of the split Lie algebra of the zero group. If an almost everywhere strongly measurable \(f\) satisfies
\[
\|f(g)\|\ \leq\ C(1+\|H\|)^q\,\Xi(g)\,\exp(\lambda(H)),
\]
and the real linear functional \(\lambda\) is strictly negative at each nonzero \(H\) in that chamber, then \(f\) belongs to \(L^2\) for Haar measure on the zero group. The bound is uniform in \(k_1,k_2\).

On the unit-norm section of the chamber, compactness gives \(\lambda(H)\leq-\delta\) for some \(\delta>0\). Rescaling gives \(\lambda(H)\leq-\delta\|H\|\) throughout the chamber. The exponential series bounds the polynomial after it is multiplied by \(\exp(-\delta\|H\|/2)\). The second half of the decay gives a factor \(\exp(-\varepsilon j)\) on Cartan shell \(j\), using \(j\leq\rho(H)\leq(\|\rho\|+1)\|H\|\).

`cartanShellDecay` bounds \(\Xi\) at rate \(c<1\). Choose \(c\) with \(c+\varepsilon>1\), then use `cartanShellVolume` at a rate \(a\) between \(2\) and \(2(c+\varepsilon)\). The integral of the squared norm on each shell is bounded by a constant times \(\exp((a-2(c+\varepsilon))j)\). Summing the resulting geometric bound over the measurable cover proves the assertion.

This is the integrability implication used after Langlands's estimate (4.14) in *On the classification of irreducible representations of real algebraic groups*, §4, Lemma 4.10, UBC typeset p. 76. [Langlands, UBC typeset edition](https://sunsite.ubc.ca/DigitalMathArchive/Langlands/pdf/irred-ps.pdf)
