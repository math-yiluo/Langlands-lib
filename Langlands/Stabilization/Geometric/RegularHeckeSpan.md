# The regular orbital span under change of maximal compact subgroup

Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 39–41, (3.10)–(3.12′), uses regular evaluations on the Levi Hecke
space. This module compares the orbital parts of these evaluations for
two choices of compact subgroups at infinity with identical central data
and height domain.

## The space of forms

`RegularArgument.expand` sends a finite formal combination of measured
regular lifts to its linear functional on the Hecke space for $K$.
For any such combination and any test for $K$, finite interpolation gives
a test for $K'$ with the same values on its support. The reverse inclusion
follows by swapping the two compact subgroups. Consequently the kernels
of expansion agree. The range equivalence `changeCompact` is obtained by
passing through the common quotient. It preserves each formal expression
and composes transitively. In particular this construction needs no
independence assertion on an indexing family with redundant lifts.

The row of `RegularLifts` is the sum of its measured arguments, each with
coefficient one. Its expansion evaluates as the sum of the ordinary
integrals. `simultaneous` preserves the values of two finite expressions
at once by interpolating on the union of their supports.

## Stable lines and normalization

`SameRegularLines` for two specified bases says that for each regular
stable class, one finite expression expands to the two basis sums up to
nonzero scalars which may differ. Interpolating that expression and the
row of any coherent lifts together transports the implication defining
`RegularKernelAt`. Thus the same Haar families satisfy `MatchesBasis`.

Conversely, given two regular normalizations for a common Haar family,
take the row of the first normalization. The regular orbital ratios and
the central character correction from `ratio_at_offset` identify its two
expansions with the required multiples of the basis sums. This proves
`sameRegularLines_of_lifts` without requiring the same central offset.

For a complete family with full central invariance that normalizes the
first basis, assume the second has ordinary realizations on regular labels
and the stably null space equals its regular stable kernel. Then
`sameRegularLines_iff` proves equivalence between matching these lines and
a compatible regular normalization on the second basis with prescribed
offsets. Sufficiency uses the transported kernel test and `normalization_iff`.
The equivalence concerns regular orbital forms only.
