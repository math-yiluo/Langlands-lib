# Simultaneous matching with a shared test on each proper Levi

For a local family $Z$ over a nonarchimedean local field of characteristic
zero, `Z.boundedClasses` is the intersection of `LocalMatching.boundedClasses`
over the elliptic occurrences. The compact regular set bounding the projections
of rows with nonzero individual source terms can depend on the occurrence.
Every test supported on regular source points gives a class in this submodule.

Assume `RowLaws` and `Z.Compatible`, including the prescribed normalizations
and comparisons for the individual Levi embeddings. Then
`matchesProper_of_bounded` gives the following implication for any test $f$
whose class belongs to this intersection. If an auxiliary family satisfies
`compatibleTests` and the elliptic equations `matchesTests` for $f$, it
also satisfies `matchesProper` for $f$. This supplies **one** test on each
proper source Levi, given pointwise by the normalized parabolic integral of
$f$, for the matching equations of all its occurrences.

For existence, assume `SliceVariation` on each elliptic occurrence.
`boundedTests` is a linear choice of auxiliary tests on the bounded submodule.
By `boundedTests_spec` the chosen tests satisfy all three conditions and
each elliptic test is supported over its strong locus. In particular
`regular_full_auxiliary` applies to any source test supported on regular
points. No variation of lower matching factors is assumed. These results
address the regular part of simultaneous transfer in Mœglin–Waldspurger,
I.4.11(i), pp. 95–96.

## Proof

For a proper occurrence choose a relevant embedding covering it. Compatibility
identifies the stable class there with the restriction of the ambient class.
The theorem `solves_restrict_bounded` then gives all lower equations at this
occurrence. This proves `simultaneous_lower_bounded`. At the level of tests,
choose the normalized parabolic test by `SourceLevi.onTests` before varying
the occurrence. Its class is the source constant term, so `Matching.solves_iff`
yields the required equations for that same test.

For a bounded class, `compactRows_of_bounded` and `transfer_compact` solve
the elliptic equations separately with support over the strong locus. This
places the class in `transferDomain`. Compose its inclusion with the linear
choice `domainTests`. The latter realizes compatible elliptic matching and
retains strong support whenever compatible with the individual stable class.
Applying the first implication gives the proper equations as well.
