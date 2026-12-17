# One local character on an invariant summand

Fix an isometric representation with continuous orbits and an extension
$k_n(a)$ of local Schwartz–Bruhat tests for each index $n$.
`HasSectionOperators` requires each extension to be continuous with compact
support and the corresponding integrated operator to be trace class, with
a common scalar normalization. Suppose also that each extension satisfies
`IsSectionExtension` and the restricted action on a complete invariant
summand has a separating irreducible admissible local model $\pi$.

`section_compression` moves orthogonal projection through the Bochner
integral. Since the summand is invariant, the resulting integrand uses the
restricted action. For any two local tests in the family, choose a compact
open subgroup under which both are bi-invariant. The compression of the
operator for the normalized subgroup indicator is trace class.
`IsSectionExtension.trace` from `KPSectionCornerTrace` now expresses both
traces as the same scalar times the respective values of the distribution
character of $\pi$.

For `section_trace`, if one test has nonzero character value, compare each
test with this one. The ratio at that fixed test determines the scalar for
each $n$. If all character values vanish then the pair calculation gives
zero trace everywhere. This argument needs no common two-sided level for
an infinite family. Finally `section_summand_traces` chooses the character
and the sequence of scalars for each summand. The resulting functions have
the form required by `IsSectionCharacter` and the summand trace hypothesis
of `ProductAssembly.operatorMoments`.
