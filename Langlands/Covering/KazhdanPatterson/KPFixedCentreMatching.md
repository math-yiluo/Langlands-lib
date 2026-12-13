# Local matching in the specified central characters

Flicker–Kazhdan, *Metaplectic correspondence* (1986), pp. 53–54 and §8,
use test functions with prescribed central transformation laws.
`AreKPFixedCentreMatching` asks for the Hecke integral identity on the two
central averages at a finite place. The ordinary average uses a given scalar
character. The covered average uses `kpFixedCentreRestriction` of the full
adelic character. The identity is tested on every matrix whose \(n\)-th
power is regular semisimple, with the twisted star map on the covered side.

`IsCuspidalRealizationLocalComponent.scalar_eq_place` identifies the ordinary
character of a local component with the character in the global power rule.
First `eq_kpTraceLocalCharacter` uses a nonzero intertwiner into the cuspidal
realization. Then `finiteIdeleInclusion_of_completion_equiv` identifies the
transported finite idele with the place inclusion. The inverse field comparison
is continuous and the forward map agrees with the embeddings of the number field.

`IsKPCompatibleCentralCharacter.component_matching` therefore specializes
`AreKPCentralAverageMatching` to the required pair by `finite_matching`. This
is a one-way implication. Matching for one pair places no explicit requirement
on other covered characters.

`AreKPFixedCentreMatching.congr` replaces either function by any other with
the same average in the corresponding character, by rewriting the identity.
`HasKPCentralAction.finite_distribution_eq` proves invariance of the covered
trace under such replacement for Schwartz–Bruhat functions. It assumes an
irreducible admissible isotypic component of a subspace with the given adelic
central action, a second countable totally disconnected locally compact
Hausdorff group topology, Borel structures, two-sided group Haar measure and
Haar measure on the centre. `finite_scalar` identifies the action on the
component. The result then follows from `distribution_eq_of_centerAverage_eq_haar`
in [`KPTraceCentralAverages`](KPTraceCentralAverages.md), which also gives the
ordinary trace invariance in `distribution_eq_of_glCentralAverage_eq`.
