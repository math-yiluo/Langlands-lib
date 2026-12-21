# Canonical labels and the split character in a slice test

In the normalized action of `NormalizedDiscrete.Datum` the split character \(\xi\) multiplies the canonical right action. This changes the spectral labels used in the selected term in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.1, pp. 1205–1206. The following translation is derived from the character twist of a representation.

For a continuous unitary character \(\chi\) and label \(s=(\nu,c)\), `canonicalLabel` returns
\[
   \bigl(\nu\circ\operatorname{centerShift}(-d\chi),\ g\mapsto\chi(g)^{-1}c(g)\bigr).
\]
Here the differential is taken at infinity. Smoothness follows from `LinearLieGroup.finiteDimensionalUnitHomSmooth` for the character valued in complex units, so the differential annihilates brackets. The trivial character case returns \(s\) directly.

`CanonicalSliceTransferStatement` assumes compactness of the outside level and uses \(\chi=B.\xi\). Take an s-finite measure with almost everywhere strongly measurable orbits of the normalized action, a family of integrable tests, and arbitrary scalar families \(I,R\). Given `DiscreteTermSeparation` for that action and `Label.parts` at \(s\), one has `DiscreteTermSeparation` with the same \(I,R,B.U\), the canonical integrated action on the tests \(g\mapsto\xi(g)f(g)\), and `levelSelectedParts` at `canonicalLabel`. It also asserts the identity of the labels when \(B.\xi=1\).

In particular one can use the measure of the height-zero fibre. Moving \(\xi\) into the test leaves the integrated operator unchanged. Inverting its action on the labels leaves the selected span unchanged.
