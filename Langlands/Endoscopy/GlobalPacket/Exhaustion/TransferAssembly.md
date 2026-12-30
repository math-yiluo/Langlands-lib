# Assembly from individual stable and proper terms

`TransferAssemblyStatement` combines `AssemblyResultsStatement` with
`EllipticSupportStatement`, `EllipticTransferStatement` and
`ProperTransferStatement`. It is a conditional step toward the discrete
classification in Arthur, *The Endoscopic Classification of
Representations*, Theorem 1.5.2, pp. 45–46, (1.5.3)–(1.5.5), and Mok,
*Endoscopic Classification of Representations of Quasi-Split Unitary
Groups*, Theorem 2.5.2, pp. 34–35, (2.5.1)–(2.5.8).

Assume `SpectralStabilizationStatement`, `Descent.TripletDescentStatement`,
`HeckeConstituentStatement`, `HeckeRealizationStatement` and
`HeckeRealization.Laws`. Take the twisted comparison data and a formula
satisfying induction and separation. The result gives `U.Conclusion`.
Given one of its comparisons and the general linear parameter data, there
is a spectral expansion satisfying `U.AtParameters`. For every family of
simple sites with the indicated spectra, lower-degree hypotheses, frames
and local models, assume `PrincipalPlaces` at the chosen site. Then the
original display of occurring pairs decomposes, its closed parameter
fibres are the same as those on the enlarged ordinary display, and a
principal matching exists.

Each principal matching gives `CoefficientComparison`. The system includes
both the principal and proper data. At a linear parameter $\psi$ take the
stable row at $t_\psi$ and the proper rows from `Spectra.proper` at that
same radius. Assume coverage by the finite levels, `LocalInvolutions` and
`CompactAt` for each infinite place. The last condition says that replacing
that coordinate of an element of the archimedean compact subgroup by the
corresponding coordinate of another member preserves membership.

Give a family of local packets. For each parameter, each factorization of
the adelic measure agreeing with its specified initial local measures,
and each level containing both initial sets of finite places, require one
of the following on the enlarged display.

* `LocalPacket.StableAt` gives the indexed coefficients of the stable
  rows and the local character identities. The parameter is elliptic or
  the selected proper inducing spaces in its level fibre are empty.
* `LocalPacket.LiftedAt` gives the data for regrouping the inducing and
  stable terms with an empty copy type, including descent on the fibres
  and reciprocal normalization of the two factors.

The conclusion constructs actions realizing the local models and gives
`Matches` on the enlarged display. `Assembled` for the original display
gives the two trace sums, the isometry onto the full discrete space from
the Hilbert sum with the packet sign condition, its coordinate ranges
under the inverse comparison, and equivariance on symmetric tests. The
local packets still specify the sign and the number of copies. No formula
for those inputs or recovery of separate representatives inside an outer
orbit follows here.
