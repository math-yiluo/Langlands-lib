# Smooth extension of the compact Cartan integral

`CompactCartanOrbitalSmoothExtensionStatement R` is a formulation in
exponential coordinates of the smooth extension principle used in Wallach,
*Real Reductive Groups I*, §7.5.4, printed p. 254. It isolates the consequence
of the jump relations for Schwartz functions with vanishing regular orbital
integrals on Cartans of positive split rank. Compare
`InvariantIntegralExtensionStatement` for the version on the ρ-cover. Here
we assume a topologically connected group of inner type. The algebraic
hypothesis `IsConnectedRealPoints` is absent. The compact Cartan hypothesis
implies that the zero group is the full group. The assertion treats every
positive system and every choice of Haar measure on the zero group.

For a function $f$ on the group that restricts to a Schwartz function on the
zero group, assume `HasVanishingSplitOrbitalIntegrals` for this restriction.
The conclusion is existence of a smooth complex function $E$ on the chosen
compact Cartan algebra. `AgreesWithCompactCartanIntegral` requires that at
all $X$ for which $\exp X$ is regular,
$$
 E(X) = e^{\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)})
         \int_{{}^0G} f(x^{-1}\exp(X)x)\,d\mu(x).
$$
The half sum is evaluated on the algebra, so no character with differential
$\rho$ on the torus is needed. The use of full conjugation measure in place
of a compatible quotient measure amounts to a constant compact Cartan volume.
This formulation uses the usual Weyl denominator, whose sign relative to the
negative half-sum convention is $(-1)^{|\Delta|}$. It specifies neither the
integral on singular elements nor a derivative formula at zero.

This module states the extension principle. In the cusp case the extra
vanishing hypothesis follows from
`IsFullGroupCuspForm.hasVanishingSplitOrbitalIntegrals`.
