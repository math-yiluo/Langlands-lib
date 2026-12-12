# Integral direct-image cohomology and Ext

For a separated finite-type scheme \(X\) over a separably closed field, write
\(\Lambda_X\) for the integral condensed ring on \(X_{\mathrm{pro\acute et}}\).
The additive equivalence `integralPushforwardCohomologyExtEquiv` identifies
the integral direct-image cohomology of a module \(N\) in degree zero with
\(\operatorname{Ext}^q_{\Lambda_X}(\Lambda_X,N)\).

The regular module on the geometric point is projective by
`ProEtale.projective_regular_of_isSepClosed` in `weil-conjectures`.
`projectiveSingleHomologyAddEquiv` applies `singleFunctorZeroHomEquiv` and the
homology shift isomorphism to identify maps from the degree-zero projective
module into a shifted complex with maps into its cohomology. The derived
inverse-image and direct-image adjunction, the direct image's commutation
with shift, and `derivedUpperStarRegularSingleIso` give
`integralDerivedHomCohomologyEquiv` over the source scheme. Here
`derivedUpperStarRegularSingleIso` uses exactness of inverse image and
`upperStarRegularIso` in `weil-conjectures`.

The degree-zero coefficient case applies `Ext.homAddEquiv`.
`integralPushforwardCohomologyExtEquiv_naturality` takes the cohomology map
associated to a coefficient morphism \(f\) to postcomposition with
`Ext.mk₀ f`. This follows from naturality of the adjunction, shift and
homology comparisons.
