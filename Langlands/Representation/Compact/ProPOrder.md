# Normalized averages for pro-p subgroups

For a smooth representation `ρ` over a field `k`, a subgroup `H` satisfying
`Cohomology.IsProPSubgroup p H` and a unit `(p : k)`, `proPAverage ρ hρ h hp`
is `normalizedAverage` for `H`. It projects onto `fixedVectors ρ H` and is
unchanged by acting on the input by any element of `H`.

This specializes the projector of G. Henniart and M.-F. Vignéras,
*Representations of a reductive p-adic group in characteristic distinct
from p*, arXiv:2010.06462v3, §3.1, p. 7 and §3.3, p. 8, last paragraph
(registered source `henniart-vigneras-2010-06462-v3`, PDF SHA-256
`053dbcb326e41488e7951f789a1c02e4da1247c64d0264888d48c913b007938f`).
As in `NormalizedAverage`, the compact subgroup need not be open in the
ambient group.

`InvertibleProOrder.of_isPGroup_quotients` uses the open normal subgroup test.
Each corresponding quotient is finite by compactness, and the `IsPGroup`
hypothesis implies that its order divides a power of `p`. Casting this
power to `k` gives a unit, so the quotient order is a unit too.
`InvertibleProOrder.of_isProPSubgroup` obtains both hypotheses from the
Library's pro-p predicate. The two projector laws then follow directly
from those of `normalizedAverage`.
