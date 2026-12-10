# Pseudo-coefficients of discrete series

`Langlands.RealReductive.PseudoCoefficientStatement` states S10.4 for
`R.IsConnectedRealPoints`, the real points of an algebraically connected
reductive group. Given a Haar measure on \(^{0}G\), the input \(\delta_0\) is
an irreducible Hilbert representation satisfying `IsDiscreteSeries` on
that slice. The split component \(A_G\) acts by the scalar character
\(\chi^{-1}\).

The function \(f\) lies in `TestFunction R χ`, so it is smooth,
transforms by \(\chi\) on \(A_G\), and has compact support on \(^{0}G\).
Its two-sided \(K\)-translates span a finite-dimensional space.
`HasTraceOn` requires that the integrated operator for the same slice
measure be trace class, with trace \(1\) on \(\delta_0\) and trace \(0\)
on every inequivalent basic representation with split character
\(\chi^{-1}\). The basic representations are `ParabolicPair.normalizedInduction`
of the data singled out by `ParabolicPair.IsBasicData`. Equivalence is a
continuous complex-linear intertwining isomorphism.

Clozel and Delorme state the trace isolation in *Le théorème de
Paley–Wiener invariant pour les groupes de Lie réductifs. II* (1990),
§5.2, Corollary, printed p. 213, and in *Pseudo-coefficients et
cohomologie des groupes de Lie réductifs réels* (1985), Proposition 1.1,
printed p. 385. [1990 paper](https://www.numdam.org/articles/10.24033/asens.1602/),
[1985 paper](https://gallica.bnf.fr/ark:/12148/bpt6k54962460)

The convention on tests with a fixed character follows the 1985 remark
on printed p. 387. Inverse split characters on the test and the
representations make the product in the integral invariant on \(A_G\).
The design's fixed-character form uses the split average of an ordinary
test and the resulting trace on \(^{0}G\). [1985 remark](https://gallica.bnf.fr/ark:/12148/bpt6k54962460)
