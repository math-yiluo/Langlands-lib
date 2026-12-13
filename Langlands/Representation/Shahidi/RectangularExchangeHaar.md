# The affine Haar change of variables for the rectangular exchange

Joining consecutive row or column blocks preserves the nested product of the scalar additive Haar measure. This identifies the source and target rectangular measures with products of the measures on their separate coordinate blocks.

For fixed invertible pivot \(g\) and fixed target block \(X\), the variable \(B\) is translated by \(g^{-1}+XYg^{-1}\), preserving its additive Haar measure for each \(Y\). Right multiplication of \(Y\) by \(g^{-1}\) pushes its additive Haar measure forward with factor \(|\det g|^c\), where \(Y\) has \(c\) rows. Negation and multiplication by the internal Weyl permutation preserve the product measure. `map_rectangularExchangeAffineEquiv` combines these facts for the actual affine substitution, and `integral_rectangularExchangeAffineEquiv` gives its scalar integral form.

For \(c=1\) this is the change of variables between formulas (4.5.1) and (4.5.2) in Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984).
