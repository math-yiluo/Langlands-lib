# One summand per ordinary fibre under residual commutator triviality

`kpOrdinaryPacketMultiplicity` proves `KPOrdinaryPacketMultiplicityStatement`. The hypothesis `KPRankTwoLocalResidualStatement` enters only for the noncuspidal case.

Consider two indices in the fibre and take an isobaric datum for the first. `kpOrdinaryPacketSupport` says either that every member is the closure of the same cuspidal realization, or that every member is noncuspidal. In the latter case apply the residual hypothesis to each member. `KPLocalCommutatorsTrivial.commute` gives commutation of the adelic right translations on each of these subspaces.

Fix an outside place and its spherical compact open subgroup $U$. The fixed space in the summand is closed and nonzero, and commutation makes it invariant. Irreducibility therefore makes the entire summand fixed by $U$. For a local element $g$, put $d=\mu(UgU)/\mu(U)>0$ and let $T_g$ be the normalized double-coset element. The formula `Hecke.inner_cornerAction_doubleCoset` pairs the action of $T_g$ against any fixed vector as $d$ times the pairing with translation by $g$. If the Hecke character is $\chi$, pairing with the difference between the translated vector and $\chi(T_g)/d$ times the original vector shows that this difference has squared norm zero.

Equality of the two outside traces and determinants gives equality of the rank-two Euler polynomials and hence the Satake evaluations. Thus the preceding scalar is the same for both summands at every outside place. `kpOutsideScalarMultiplicity` gives equality of the summands, which gives equality of their indices by subtype extensionality. The sum of weights reduces to the single term at any specified member.
