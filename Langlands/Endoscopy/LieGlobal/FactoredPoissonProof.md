# Extracting the common covolume from the stable expansion

`factoredPoisson` applies `stablePoisson` and chooses stable bases for the union of the two contributing sets by countability of the rational Lie algebra in finite coordinates. For any of the allowed larger regular sets and bases, `lieOrbital` gives measures at each base because its stabilizer is commutative. Every `classVector` over that base is stably conjugate to it and hence regular. Apply `stableCovolume` to each pair and choose a family with the transported stabilizer measures and the same rational masses.

`HasStableExpansion.factor` works on one side at a time for any family with the same masses. If a stable class contains a contributing vector, `classVector_covers` gives a rational representative and a rational conjugator to that vector. Left translation by the inverse diagonal conjugator gives a nonzero value for the representative. Its positive real covolume from the stable expansion passes to the base by the equality of masses.

For each inner sum, `factor_terms` expresses the weighted terms as the common coefficient times the orbital integrals. If that coefficient is zero, no representative contributes, so the orbital integrands vanish everywhere. In this case the unweighted family is identically zero. Otherwise summability follows by cancelling the nonzero scalar. `extract_mass` takes this scalar outside the inner sum and preserves the outer `HasSum`.

Applying the one-sided result to the test and its Fourier transform gives both expansions with the same integral. Applying the positivity conclusion to the transported family gives positivity for every base whose class meets the union, independently of any further choice of measures on rational representatives.
