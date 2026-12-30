# Surjectivity on tempered characters

`TemperedRestrictionStatement` gives the tempered refinement immediately after (2) in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.2.4, p. 328, in integrated distribution coordinates.

Let \(G,H\) be second countable locally compact Hausdorff totally disconnected groups, with \(H\) nonarchimedean. Use Borel measurable structures on these groups and their quotients by the centre. As in `SpectralRestrictionStatement`, take a `TwistExtension` \(G\xrightarrow i H\xrightarrow q D\) with origin \(t\), satisfying `Untwists`, with finite \(D/q(Z(H))\). The twist \(\theta\) fixes \(Z(G)\) pointwise, as in the inner case.

For Haar measures \(dg,dh\) the unique linear restriction \(L\) on the ambient irreducible admissible character span has range `twistedSpectrum`. On the character of each such \(\rho\), it has value
\[
   f\longmapsto\operatorname{tr}\big((\rho\circ i)(f)\rho(t)\big).
\]
The restricted action is admissible. For every choice of Haar measures on the two central quotients, the image under this same \(L\) of the span of `temperedGenerators` is exactly `twistedTempered`.

The two tempered spans use `IsTemperedModCenter` on the underlying irreducible action. This requires admissibility, a smooth unitary central character, and \(L^{2+\epsilon}\) absolute matrix coefficients against smooth dual vectors on the central quotient for all \(\epsilon>0\). The twisted generators use an invertible intertwiner \(U\) satisfying \(U\pi(g)=\pi(\theta(g))U\). The spans allow arbitrary nonzero scalar multiples of these intertwiners. As in the full spectral restriction, the carrier universe is fixed on both sides.
