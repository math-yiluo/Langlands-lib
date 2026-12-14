# Extension by spherical tests

`levelPointHaar` normalizes Haar measure to give a compact open level volume one, using the default Haar measure when the level is not compact open. If adelic Haar measure is right invariant, splitting off a single place gives right invariance of this local choice as in `HarrisClozelSignatureHaar`.

`exists_spherical_matchingExtension` constructs `IsMatchingExtension` for two finite sets of rational primes. The original set must contain all the finite bad places. The division levels must be compatible with the good rational levels and open at the CM places outside the original set. At the places newly selected, take any rational, compactly supported division tests bi-invariant under these levels.

The proof uses adelic unimodularity for the two connected reductive groups and transports it to the rational division group by restriction of scalars. At each new rational prime, the grouped division test satisfies the rational level criterion by `isRationalLevelTest_divisionPrimeProduct`. The two good levels there are compact open. Apply `exists_matching_unitaryLevelTest` with the normalized measures, assuming spherical base change existence and the spherical fundamental lemma. Choose these unitary tests at the new primes and keep the original products elsewhere. The new unitary tests also satisfy the rational level criterion.

This construction supplies the extension condition of `exists_extended_trace_multiplier` when the selected set is enlarged. The initial matching on the original set is a separate hypothesis of that comparison.
