# The trace Casimir after shifting by \(2\rho\)

`RealReductiveGroup.compactCartanLowestKTypeWeight Δ lam` is
\(\Lambda=\lambda+\rho-2\rho_K\), where \(\rho_K\) is the half sum of
compact positive roots. This is the lowest \(K\)-type highest weight
formula used in Knapp, *Representation Theory of Semisimple Groups*
(1986), pp. 462–464.

`RealReductiveGroup.traceCasimirNoncompactAction_apply_of_two_rho_bottom`
computes the noncompact Casimir on a lowest weight vector of weight
\(-2\rho\). The proof regards it as a highest weight vector for the
opposite positive system. The opposite compact roots are the negatives
of the original compact roots because the dagger and Cartan involutions
commute. The full and compact Casimirs on this vector have respective
scalars \(8\langle\rho,\rho\rangle\) and
\(4\langle\rho+\rho_K,\rho\rangle\). Their difference is
\(4\langle\rho-\rho_K,\rho\rangle\).

`RealReductiveGroup.lift_traceCasimir_apply_of_two_rho_bottomTensor`
assumes a first factor with lowest compact highest weight \(\Lambda+2\rho\)
and the full trace Casimir scalar for \(\lambda+2\rho\). It also assumes a
second factor with the weight and involution properties of the
\(-2\rho\) lowest weight module. On any nonzero compact highest weight
tensor of weight \(\Lambda\), the theorem computes the full trace Casimir
scalar as \(\langle\lambda,\lambda\rangle-\langle\rho,\rho\rangle\).
The proof combines the factor scalars with the compact highest weight
Casimir on the tensor and expands the symmetric pairing. This is the
Casimir calculation underlying Knapp's equation (12.62), p. 464.
