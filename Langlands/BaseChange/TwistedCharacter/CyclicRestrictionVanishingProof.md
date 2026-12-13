# Vanishing of the twisted distribution under reducible restriction

`cyclicRestrictionVanishing` proves the cyclic restriction input for the comparison of regular and spherical traces in Labesse (1990), Proposition 9, pp. 527–528.

The kernel of the projection of the semidirect product onto the cyclic group is the image of the original group. Pulling back an irreducible representation of that image along a surjection preserves irreducibility. Thus reducibility on the original group gives reducibility on the kernel. The lift $t$ of the generator satisfies $t^d=1$, and nonnegative powers represent every coset by the natural representatives of residues modulo $d$.

`CyclicCommutant.exists_equiv` supplies an automorphism $e$ commuting with the restriction and satisfying $\rho(t)e=z e\rho(t)$ with $z\ne 1$. The invariance theorem `twistedDistribution_eq_of_equivariant` identifies the distributions with operators $z\rho(t)$ and $\rho(t)$. By linearity in the operator the difference is $z-1$ times the second distribution, forcing it to vanish.
