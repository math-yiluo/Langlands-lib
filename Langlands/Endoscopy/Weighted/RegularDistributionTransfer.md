# The regular Lie input of MW VII.9.2

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
VII.9.2, p. 924, use the nonstandard identity on Lie distributions
supported on classes regular in the ambient Lie algebra. The Levi
distribution map and coefficient are from III.6.4, p. 384, in particular
(2) with the dual measure lines.

`matchedCenter` builds `DualCenterData` from the supplied
`SimpleCorootMatching`. It restricts the common action on the first root
system to its simple roots and uses the matching's orbit labels, Levi
subset and positive coroot scales. In these coordinates
`RegularDistributionTransferStatement` asserts existence of a positive
common denominator for the simple scales and, for every such clearing,

$$ n^{-a_{M_2}}|\ker\widehat j_n| = \rho.\mathrm{coefficient}(M). $$

Here $a_{M_2}$ counts omitted orbits. A clearing for all the scales as
in III.6.4 restricts to one for the simple scales. This calculation uses
the coordinate model of `DualCenterData`, `FixedOrbitIndexStatement`
and `DualCenterData.LatticeComparisonStatement`.

The second assertion takes the data of `PairedTransferStatement` with
destination $L$ of characteristic zero. Assume the prime bound, ordinary
comparisons, support over $L$ and integral identity over the source.
In fixed Haar coordinates let $D,E$ be orbital test families, $i,j$ the
indices of the regular stable orbital generators in those families and
$J$ a linear map of distributions. Require $J$ to take the generator
at $i(b)$ to the generator at $j(j_Y b)$, and require the two linear
forms $S,T$ to have the destination tower values on their respective
generators. This is where the identification with corresponding measures
enters. No equation relating the two forms is assumed.

For any subset $U$ of the first regular parameters, $J$ maps the span
of the generators over $U$ onto the span over $j_Y(U)$. On that first
span the assertion is

$$ S(\delta) = n^{-a_{M_2}}|\ker\widehat j_n|\,T(J\delta). $$

The span is `OrbitalGerm.regularSpan`, so it consists of finite linear
combinations. Only the specified action on generators matters. Realizing
the test spaces, maps and forms geometrically is an input. The passage
through exponential and the removal of the regular support condition in
VII.9.2 are separate from this Lie comparison.
