# Characters of limits at a regular parameter

On a connected group with compact Cartan $t$, let $\lambda$ be a regular Harish-Chandra parameter dominant for $\Delta$. The theorem `IsLimitOfDiscreteSeries.eq_regularCharacter_of_regular` compares two unitary limits with these same data. For the same Haar measure and trivial split character their regular character functions agree on the regular set. The Hilbert spaces may belong to different universes.

## Regularity under change of Cartan

`HasRegularRealCorootValues` says that every form giving the specified infinitesimal character on a theta-stable Cartan takes nonzero real values on all normalized coroots after complexification. This condition is derived from the coroot transport in `CompactCorootTransport` and the Weyl orbit characterization of equality of highest weight parameter characters. Indeed, transport the imaginary compact parameter to the given Cartan, then take a Weyl translate to obtain the required form. Both operations preserve the description of evaluations by compact coroots, where regularity gives nonvanishing.

In particular `HasRegularRealCorootValues.normal_ne_zero` applies the complex inverse Cayley transformation to the normalized coroot of a real root triple. It becomes $-i$ times the image of the compact normal. Vanishing on that normal would contradict nonvanishing on the transformed coroot.

## Comparison of the characters

This is a regular case of the uniqueness argument in `ZeroSplitRateTests`. Regularity implies nondegeneracy and excludes any singular pair. The two limits have polynomially bounded Cartan expansions and satisfy Weyl wall matching by `limit_expansions_matching`. Their difference inherits both properties and is invariant under conjugation on regular elements. On the compact Cartan the dominant positive system equals the one defined by the parameter. Thus `IsLimitOfDiscreteSeries.compactCartanCharacter` gives the discrete series formula for each limit. `compactCartanFormulaOrbit` applied with the identity Weyl element gives equality there. The remaining tests in `eq_zero_of_one_pair_of_weylMatching` require a vanishing compact normal, already excluded above. This gives equality on the full regular set.
