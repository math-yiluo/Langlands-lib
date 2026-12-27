# Smooth normalization of the root integrals

`Normalization.Smooth` requires `SmoothHolomorphic` for each family
chosen by a normalization. `RatioIntegral.HasSmooth` expresses existence
of such a choice for one pair of labels.

The construction refines the gallery induction of
`IntegralSystem.exists_family`. In a single chamber the normalized family
is chosen to be left translation, constant in the fixed picture. In a
length-additive triple the middle representation and parameter are
identified by the two ratio identities. `Product.normalizedBy_join`
identifies the joined family with the scaled direct integral, and
`Product.smoothHolomorphic_join` proves holomorphy for all smooth inputs
and continuous linear tests on its regular domain. Consequently
`IntegralSystem.exists_smooth` requires only the adjacent case with
representatives equal to one in addition to the integral system.

`RootSpectrum.exists_smooth` supplies that case from the hypotheses of
`RootSpectrum.system_of_tests`. These are an irreducible unitary source,
nonzero root volume scale, Cartan-paired bases, trace-dual axes and the
unnormalized line tests. For an adjacent pair, the trace direction gives
the opposite refinements, and `RootBases.normalize_of_tests` gives the
normalized wall pair. Its forward family is smooth holomorphic by the
one-wall continuation theorem. The singleton crossing formula and
uniqueness of integral continuation identify its normalization.

For the root measures with any `RatioMultiplier`,
`RootBases.meromorphic_smooth` applies the direct continuation comparison
of `SmoothHolomorphic.meromorphic` to a smooth normalization. The result is
`IsMeromorphicOn` for each scalar coefficient in the fixed pictures, on
the parameter space of the source label with the chosen regular set.
The product and inverse theorems for `Normalization` apply to this very
choice under the integral system hypotheses.
