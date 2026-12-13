# Coefficient Frobenius and scaling of the series evaluation

`coeffFrob` acts on each series coefficient by the $p$-power map of $k$,
leaving exponents unchanged. It acts additively on full covectors by using
the prime field as base. This module derives the coefficient transformations
for `seriesEval` used in the diagonal construction of the Cartier pairing
from Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter III §5.2.
The evaluation assumes Witt summation and the module hypotheses of
`CartierSeriesEvaluation`.

An additive transformation that acts coefficientwise and sends the entries at
exponent $1/p^i$ to the corresponding entries of a second matrix takes every
partial sum to its counterpart, provided zero coefficients stay zero. Comparing
eventual values at a fixed position and exponent proves the identity on the
limits. For `dualF` this gives `seriesEval_dualF` by column shift and coefficient
Frobenius.

For a compatible system $r_{i+1}^p=r_i$, multiplication of the functional by
$[r_0]$ multiplies row $i$ by $r_i$. Indeed, the iterated dual Verschiebung
twists the scalar to $[r_i]$, and the head of a finite field covector scales by
$r_i$ by reversing a Witt window. This agrees with the weight of $1/p^i$,
which proves `seriesEval_scale`. Taking all roots zero gives vanishing of every
constant term because the weight at exponent zero remains one. Finally
`roots_exist` obtains a compatible system starting at any field element by
inverse Frobenius.
