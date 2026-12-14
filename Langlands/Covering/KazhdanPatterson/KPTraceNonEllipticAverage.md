# Local scalar averaging and regular orbital integrals

For a regular semisimple element $x$ of positive rank over a nonarchimedean local field of characteristic zero, `kpTraceLocalScalarOrbit` sends $([g],a)$ to $a g^{-1}xg$. Here the quotient is the left quotient by the centralizer of $x$ and $a$ acts through scalar matrices.

`kpTraceLocalScalarOrbit_proper` uses the determinant bound `kpTraceScalarBound` to confine the scalar to a compact set when the image is in a compact set. Undoing those scalars leaves a compact bound on the conjugates. The regular orbit is closed and homeomorphic to the centralizer quotient, so the preimage is a closed subset of a compact product.

For continuous compactly supported tests and a continuous character, `kpTrace_orbital_glCentralAverage` now follows by Fubini with measures finite on compact sets. The joint integrand has compact support by properness. The orbital integral of the central average equals the character weighted integral of the orbital integrals of scalar translates.

`kpTraceOrbitalZero.scalarTranslate` identifies the centralizers before and after scalar multiplication and transports the orbital measure without rescaling. Since scalar multiplication preserves regular semisimplicity and nonellipticity, `HasVanishingNonEllipticOrbitalIntegrals.glCentralAverage` deduces the vanishing condition for the average from that for the original test. This gives the linear averaging step for the auxiliary place in the trace comparison.
