# Casimir multipliers tending to the identity

`Langlands.RealReductive.kFiniteMultiplierLimit` proves
`KFiniteMultiplierLimitStatement` with the given Borel structure on the full
subgroup. The construction uses the same wave averages for all the Haar
measures, with the kernels formed using the measure transported to the
ambient group.

Choose the invariant trace form `traceCasimirForm` and the signed orthonormal
basis from `exists_adapted_orthonormal_basis`. The sign equations give
adaptedness by `isAdaptedBasis_of_lieTraceForm` and centrality by
`casimir_mem_envelopingCenter`. The measure `measureFromTop` on the ambient
group is Haar and regular. Right invariance follows from
`isMulRightInvariant_haar`, and hence the measure is also inversion invariant.

Use `casimirMultiplierDistributionAction` and `casimirMultiplierTestAction`.
Their integrated representation formulas follow from the corresponding
`_of_character` theorems. These use the specified infinitesimal character
directly, so the inner type hypothesis needs no separate application.
`CasimirMultiplier.exists_normalized_shrinkingProfiles` at zero supplies one
sequence for both limits. Apply the weak convergence results of
`CasimirMultiplierDistributionLimit` and `CasimirMultiplierTestLimit`, using
continuity of the smooth probe for the latter. `integral_measureFromTop`
transfers both conclusions back to the original Haar integral.
