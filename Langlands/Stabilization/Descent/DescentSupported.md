# Support of the individual transfers before cancellation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.3.7, p. 794, test one nonzero transfer at a time. For a good parameter $x$ the four necessary conditions are good level, ellipticity, realization at each place, and triviality of the two character restrictions. These form `DescentLocus`.

`DescentSupported.Supported` applies these conditions to a nonzero principal value and to any single nonzero weighted transfer from a parameter mapping to $x$. It refers to the actual weighted transfer map of the datum. A nonzero total transfer over the norm fibre is unnecessary.

`DescentSupportedStatement` gives this assertion under the local diagrams, germ, character, rational support and ellipticity inputs of `SupportData`, with the indicated comparison statements as premises. It also gives the following consequence. Multiply each auxiliary value at each source occurrence and parameter by any complex scalar before summation. Outside the four conditions, at a good parameter, the invariant coefficient, every proper datum's term and the full scaled expansion vanish. Thus the nonexceptional comparison for this scaled family is equivalent to the comparison restricted to the four conditions. The result includes the coefficients of VII.3.2, p. 789, and the inverse-square rescaling used to compare them with VII.5.8, pp. 828–830. No scalar is required to be invertible.

The distinction between a transfer and its sum matters here. Vanishing of a sum alone need not persist under different scalars on different source parameters.
