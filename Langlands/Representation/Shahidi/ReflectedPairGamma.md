# Reflection with the same additive character in both orders

For generic representations \(\pi_1,\pi_2\) of ranks \(m+1<n+1\) with central characters \(\omega_1,\omega_2\), use a fixed additive character and self-dual measure. Let \(G\) denote the symmetric JPSS gamma factor for \(\pi_1\times\pi_2^\vee\), and \(\Gamma\) the factor for \(\pi_2\times\pi_1^\vee\). The duals here are smooth contragredients. `HasReflectedPairGamma` records the two gamma relations together with
\[
 \omega_1(-1)^{n+1}\omega_2(-1)^{m+1}\,G(X)\,\Gamma(q^{-1}/X)=1.
\]
`exists_reflectedPairGamma` proves existence in independent representation universes.

The proof first uses inverse-transpose pullbacks. The two unequal-rank gamma equations for the original and dual models use opposite additive characters and the same Haar measure. `unequalRankGammaEquation_reflection_mul` and involutivity of rational reflection give the product identity with the reflected argument on the larger-first factor. Applying `genericGamma_characterChange` at minus one gives the displayed signs. The absolute value and spectral monomial contribute one, and inversion of the second central character leaves its value at minus one unchanged. Finally `inverseTransposeSmoothDualEquiv` transports the factors to the smooth contragredients.
