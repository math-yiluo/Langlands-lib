# Indices of local unit power subgroups

Let \(F\) be a nonarchimedean local field, \(\mathcal O_F\) its valuation
ring, and \(n\) a natural number whose image in \(F\) is nonzero. Put
\(m=|\mu_n(F)|\). `KPLocalUnitPowerIndexStatement` states that the power
subgroups in the integral units and in the full unit group each have finite
index, with values
\[
 [\mathcal O_F^\times:(\mathcal O_F^\times)^n]
    = \frac{m}{|n|_F},\qquad
 [F^\times:(F^\times)^n] = \frac{nm}{|n|_F}.
\]
The subgroups are the ranges of the actual power homomorphisms on
`(FML.ringOfIntegers F)ˣ` and `Fˣ`. Their indices are natural numbers and the
formulas compare them in \(\mathbb R\) using
`LocalField.residueNormalizedAbsoluteValue`. The integer \(n\) may be
noninvertible in the valuation ring. The hypothesis that its image in the
field is nonzero gives the range where the source's power map has nonzero
Jacobian and the displayed formulas have finite values. The numerator uses
all roots of unity of order dividing \(n\) that are in \(F\).

Kazhdan and Patterson compute the first index with the multiplicative Haar
measure of the integral units. The power map has kernel of size \(m\) and
scales local measure by the residue-normalized absolute value of \(n\).
For the second index the additive valuation gives the further factor \(n\)
from \(\mathbb Z/n\mathbb Z\). In the case \(|\mu_n(F)|=n\) used for the
covering group, the second index is \(n^2/|n|_F\). The proposition states
both index formulas.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), Lemma 0.3.2, p. 56 (PDF p. 23). The application with \(m=n\) appears
in the proof of Lemma I.2.5, p. 66 (PDF p. 33).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
