# The weighted Fourier estimate for subgroup-invariant distributions

`SubgroupInvariantFourierBound` concerns a finite dimensional semisimple
algebra over a characteristic zero nonarchimedean local field. Suppose $Γ$
is an open finite index subgroup of the units containing the commutator
subgroup. For a $Γ$-invariant distribution supported in the closure of the
full conjugation saturation of a compact set, the Fourier transform with
respect to an invariant pairing has a locally integrable density whose norm
times the square root of the absolute adjoint discriminant is bounded on
each compact set.

The proof of `subgroupInvariantFourierBound` extends the dimension induction
in `RegularOrbitalFourierBoundProof`. First prove the bound for all regular
subgroup orbital distributions. In a commutative algebra the orbital map is
constant, so integrating with the restricted quotient measure gives a scalar
multiple of a unitary character. The adjoint weight is continuous and hence
bounded on compact sets.

In the noncommutative case `subgroupOrbitalFourierRegularityFromHowe`
supplies local integrability. To apply `subgroupOrbitalFourierBoundFromAnnuli`,
consider every regular subgroup orbital on the same algebra. Away from the
central translates of nilpotents the elliptic estimate follows from
`subgroupEllipticFourierBoundOffCenter` by induction. For nonelliptic sources
`subgroupNonellipticFourierBound` already gives the compact weighted bound.
Uniqueness of locally integrable densities gives the local essential bound
for any representative. The annulus argument yields the compact estimate
also across the exceptional set. Finally `subgroupInvariantFourierBoundFor`
passes from regular orbitals to the stated distributions.
