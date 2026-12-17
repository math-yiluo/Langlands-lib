# Lie modules of fixed Weil groups

The Lie calculation in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §3.8, pp. 48–49, uses the differential of the comparison with the
fixed Weil restriction of a split torus. This module derives the calculation
directly from affine points, over a commutative ring \(R\).

Let \(W\) act on an \(R\)-algebra \(B\) and a character group \(X\) through
\(\rho\) and \(\tau\). The module `tangent` consists of additive functions
\(y:X\to B\) satisfying \(y(\tau(w)x)=\rho(w)y(x)\). For a comparison \(j\)
from the affine points of an affine group \(G\) to the fixed Weil points,
`TangentComparison` means that every component is injective and that
every dual number point reducing to the identity lifts along \(j\).
An isomorphism has this property.

`differential` evaluates \(j\) on a point of the identity kernel over
\(R[\varepsilon]/(\varepsilon^2)\). The tensor product of the cover with
the dual numbers is the dual number algebra of \(B\). The augmentation
calculation `reduce_eq_one_iff` says that each character value has constant
coefficient one. Its coefficient of \(\varepsilon\) is thus additive in
the character and in the Lie vector. Scaling \(\varepsilon\) gives
\(R\)-linearity.

Under `TangentComparison`, `differentialEquiv` identifies the Lie module
with `tangent`. The two coefficients determine every character value and
injectivity of \(j\) gives uniqueness. Conversely `infinitesimal` constructs
the point with values \(1+\varepsilon y(x)\). It lifts by hypothesis, and
injectivity after reduction puts the lift in the Lie kernel.

`differential_naturality` treats a group morphism compatible on dual points
with an equivariant cover algebra map \(g:B\to C\). Naturality of the dual
number tensor identification shows that the Lie map sends each coefficient
\(y(x)\) to \(g(y(x))\).
