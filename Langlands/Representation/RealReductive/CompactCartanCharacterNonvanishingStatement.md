# Nonvanishing on the compact Cartan

`CompactCartanCharacterNonvanishingStatement` concerns a function \(\Theta\)
satisfying the discrete series character formula for a regular parameter on a
compact Cartan. Given exponential surjectivity on compact Cartans, it asserts
that \(\Theta\) is nonzero at some regular element of that Cartan in \(^{0}G\).

This is a consequence of the finite alternating character sum in
Harish-Chandra, *Discrete Series for Semisimple Lie Groups II*, §41, Theorem
16, printed p. 96. In the compact Cartan formula formalized in
`IsDiscreteSeriesCharacterFormula`, the terms at the frequency of the original
parameter correspond to Weyl elements fixing that parameter. Their determinants
are positive. Independence of exponentials along a generic Cartan direction
then prevents the sum from vanishing on all regular points. The exponential
surjectivity premise identifies the compact Cartan Weyl quotient with its
faithful action on the Cartan Lie algebra.
