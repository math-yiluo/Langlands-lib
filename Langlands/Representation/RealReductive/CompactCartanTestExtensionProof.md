# Smooth extension through compact Cartan walls for compact tests

`Langlands.RealReductive.compactCartanTestExtension` proves `CompactCartanTestExtensionStatement` for a connected-real-points group, an elliptic Cartan subalgebra and a positive system, with the compatible measures in the statement. The extension problem is the compact-wall part of condition I2 in Bouaziz, *Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2, printed pp. 579–580. The normalization of the invariant integral follows Wallach, *Real Reductive Groups I* (1988), §7.4.8, printed pp. 248–249, with the Weyl denominator on the ρ-cover as in `InvariantIntegral` (compare Knapp, *Representation Theory of Semisimple Groups* (1986), §X.3, printed p. 349).

Choose the function `invariantIntegral` itself on the whole ρ-cover. Agreement at regular points then holds by definition. Smoothness is required only where all positive noncompact imaginary root characters differ from one.

Fix such a point $x$ with base point $b$. The lifted exponential curve in the definition of smoothness lies in the cover, so evaluation of the extension by zero on this curve gives the invariant integral at $x\widetilde{\exp}(Y)$. Its base point is $b\exp(Y)$. The two factors are smooth at $Y=0$ for the following reasons.

* `EllipticRhoDenominatorSmooth` treats the signed Weyl denominator. The real-root sign is one and the other terms are smooth even when a compact imaginary factor vanishes.
* `CompactOrbitalSmooth` treats the unweighted orbital integral. Connected real points give inner type by `connectedRealPointsInnerType`. The root condition rules out nonzero fixed polar directions in the norm-one Lie algebra. The growth estimate along polar rays then confines the conjugators meeting the test support to a common compact set near $b$. Quotient integration and differentiation over that compact set give smoothness. Only smoothness and compact support of the Schwartz test are needed here.

Multiplication proves smoothness in the prescribed cover coordinates, including points on compact imaginary walls.
