# The finite exponential calculation in the split-Cartan matching formula

With the split ray parametrized by \(t\), `schmidSplitCartanExpansion`
forms the finite sum \(\sum_w a_w e^{\ell_w(x)+r_w t}\), using the
compact coordinate \(x\) and real rates \(r_w\).

The theorem `schmidSplitCartanExpansion_coeff_eq_zero_of_growth` assumes
an eventual polynomial bound for each \(x\) and linear independence of
the compact exponentials with any given split rate. If a positive rate
has a nonzero coefficient, there is a largest active rate \(R>0\).
After multiplication by \(e^{-Rt}\), the bound forces the limit at
\(+\infty\) to be zero. Termwise limits express it as the sum of compact
exponentials at rate \(R\). Their linear independence forces all
coefficients there to vanish.

The theorem `schmidSplitCartanExpansion_eq_numerator` takes the
signed matching equation \(a_w-a_{s w}=b_w-b_{s w}\), where \(s\)
reverses the split rate and \(b_w\) is the compact Weyl sign extended
by zero to the complex Weyl group. The equation uses signed
coefficients because a reflection reverses the Weyl sign. When the
rates are nonzero, the growth calculation eliminates one index of
each pair. Substituting for the other coefficient and reindexing the
reflected sum gives `schmidSplitCartanNumerator`. The compact positive
system selects the negative rates in the ray convention of (72).

The layer of Harish-Chandra's argument represented here is the
coefficient calculation. The chamber expansion, the matching equation,
and the growth and independence hypotheses enter explicitly.

Harish-Chandra, *Discrete Series for Semisimple Lie Groups I* (1965),
§§13–14, Lemmas 25–28, pp. 270–272, gives the expansion, the equality of
the paired coefficients in the unsigned convention, and the restrictions
from temperedness. Schmid applies these rank-one chamber calculations
in formula (72). [Wilfried Schmid, *Two Character Identities for
Semisimple Lie Groups* (1977), p. 218.](https://doi.org/10.1007/BFb0087922)
