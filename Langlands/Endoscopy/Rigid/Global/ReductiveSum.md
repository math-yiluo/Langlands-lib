# The sum obstruction on local reductive norm groups

The lower row in Kaletha, *Global rigid inner forms and multiplicities
of discrete automorphic representations*, §3.8, Theorem 3.8.1, uses a
direct sum of local norm groups and the torsion subgroup of
\(\pi_1(G/Z)/I\pi_1(G)\) as obstruction group. `reductiveLocalizations`
collects the localized cocharacters with their proved finite support.
`reductiveSum` uses the inverse comparison of the completed presentations,
then projects to the full augmentation quotient and adds. It takes the
same compatible choices of tori as localization.

`YbarTorsion.le_torsion` puts each local norm group inside the torsion
subgroup of its local quotient. `reductiveToFamily` applies these
inclusions and transports the classes to the stabilizer quotients.
On the localization of a global class this recovers the ordinary
family of orbit sums of its underlying torsion class. Consequently
`reductiveSum_localizations` proves vanishing of the sum on every
global image.

`reductiveSum_eq_zero_iff` reduces the converse for an admissible tower
to `CocharacterExactStatement`. That hypothesis supplies a global
torsion class with the specified localizations in the stabilizer
quotients. Each completed localization belongs to the local norm group.
By `ReductiveLattice.isNormZero_iff`, a representative has norm zero at
a splitting level. Equivariance transports this property back to the
decomposition action. `eventuallyLocalNormZero_of_completed` applies
the local refinement criterion, and `mem_globalNorm_of_local` now
puts the global class in the union of norm kernels. Its localizations
agree with the original family by the inverse comparison identities.
