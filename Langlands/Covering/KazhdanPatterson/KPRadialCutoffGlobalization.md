# Radial globalization retaining a prescribed cutoff

`KPRadialCutoffGlobalizationStatement` concerns a totally complex number field, a finite family of distinct finite places with specified irreducible square-integrable representations, at least one supercuspidal, and one further finite place $w$. Assume `KPAdmitsEllipticCutoffs w Q`, so that every regular elliptic element admits arbitrarily small tests satisfying $Q$ with nonzero orbital integral there.

`kpRadialCutoffGlobalization` gives a cuspidal presentation with unitary central character, realizing the specified representations up to unramified unitary determinant twists. Away from the family and $w$ the realization has local integral fixed vectors. The initial ordinary radial kernel for suitable radii has nonzero trace at infinity. At $w$ the local representation is square integrable and its character distribution is nonzero on some test satisfying $Q$, for a Haar measure obtained from the presentation.

## Proof and origin

This is an internal refinement of `kpGlobalRadialTensorTrace` and `kpRadialGlobalization`. In `kpRadialCutoffTrace` the rational orbit is chosen first, with the required nonvanishing germs away from $w$. Choose the radii so that the initial kernel is positive at its infinite component. `kpIsolateWithCutoff` then isolates the orbit while preserving $Q$ and regular elliptic support at $w$. The cuspidal trace reduces to its single geometric term. Replacing the prescribed factors with nonnegative bumps proves nonvanishing for the outside factor, and the local orbital integrals give nonvanishing for the original tensor.

Use the discrete-series selection tests, with vanishing constant terms at one supercuspidal place. `kpGlobalTestPresentation` supplies a cuspidal summand detected by all the individual tests. Genericity and detection on regular elliptic support give square integrability at $w$. Keeping that same local test and its measure supplies the extra conclusion.
