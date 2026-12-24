# Exponential in cocharacter coordinates

For an additive group $X$, `LatticeExponential.Dual X` consists of homomorphisms from $X$ to $\mathbb C^\times$. `Forms X A` writes the additive forms with values in $A$ multiplicatively so that complex and integral forms use the same convention as `TorusLogarithm`. The pullbacks `dualMap` and `formMap` are precomposition.

`exp` acts pointwise by $z\mapsto\exp(2\pi i z)$, the convention of `LocalDuality.ExponentialCup`. It commutes with pullback. The scalar map is onto by the complex logarithm. For $X$ free over the integers, the projective lifting property then gives a logarithm which is additive on the entire lattice.

`period` recovers an integral form from a logarithm mapping to the identity. The kernel formula for the complex exponential gives an integer at each element of $X$. Injectivity of the integer inclusion proves additivity, multiplicativity as a function of the logarithm, and the compatibility `period_map` with pullback. These identities allow period evaluation in `TorusLogCup` to be expressed using ordinary lattice maps.
