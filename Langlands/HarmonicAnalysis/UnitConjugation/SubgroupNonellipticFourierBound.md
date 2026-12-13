# Nonelliptic subgroup orbits and the weighted Fourier bound

`SubgroupNonellipticFourierBound` gives the dimension induction step for
regular nonelliptic elements of a finite dimensional semisimple algebra
over a characteristic zero nonarchimedean local field. For any open finite
index subgroup of the units containing the commutator subgroup, the Fourier
transform of the corresponding orbital distribution has a locally integrable
density whose norm times the adjoint weight is bounded on compact sets,
assuming `SubgroupOrbitalBoundsBelow` in strictly smaller dimensions.

The proof combines `subgroupOrbitalFourierDescent` with the weighted
argument of `nonellipticFourierBound`. A noncentral commuting idempotent
puts the element in a smaller Levi algebra, where it is regular. Transport
centralizer Haar measure along the centralizer isomorphism and choose a
compatible quotient measure. The parabolic orbital formula supplies both
convergence on the Levi and a finite expansion with averaging over a compact
open subgroup of the compact factor in an Iwasawa decomposition.

Apply induction for `parabolicLeviSubgroup`, then conjugate its density for
each summand. Conjugation preserves additive Haar and the adjoint weight
and carries compact sets to compact sets. `subgroupParabolicWeightedDensity`
transfers each estimate to the ambient algebra. Compatibility of the
Fourier transform with conjugation and the averaged constant term identifies
the test pairings. A final conjugation, finite sum and division by the
positive orbital measure constant produce the claimed weighted density.
