# Weak convergence of the distribution multiplier

Suppose the time profiles integrate every continuous scalar function to a
sequence converging to its value at zero. Then the distribution multipliers
converge weakly to the original distribution against smooth compactly supported
tests. For compact densities and radii shrinking to zero,
`tendsto_integral_casimirMultiplierDistributionAction_mul` allows all smooth
probes on the group. These hypotheses hold for the profiles from
`CasimirMultiplier.exists_normalized_shrinkingProfiles`.

The argument uses the following consequences of the Cartan wave calculus.

* The wave average commutes with the shifted Cartan operator $P$ on tests.
  This follows by applying the injective resolvent and using its commutation
  with the average on $L^2$. The evaluation bound in `CartanTestEvaluation`
  and extension of bounded linear functionals express evaluation at the
  identity as a continuous functional applied to $P^{\dim G+1}f$ in $L^2$.
  Move this power through the average and apply the time profile hypothesis
  to a continuous scalar wave coefficient. The wave at time zero is the identity.
* `leftConvolutionTranspose` applies inversion, right convolution and inversion
  again. Invariance of Haar measure under inversion and the right convolution
  pairing from `RightDistributionConvolution` show this is the transpose of
  left convolution. At the identity its value on $q$ is $(a q)(1)$.
* In a right compact Casimir eigenspace, move the distribution from the wave
  kernel to the test by this transpose. The kernel formula reduces the limit to
  the evaluation result above. Add the identities using `compactDistribution_induction`.
* For a density, cut the probe off smoothly on a neighborhood of the closed
  Cartan tube of radius one. The support bound keeps all sufficiently late
  integrals unchanged, and the density integral is unchanged since the tube
  contains the maximal compact subgroup.
