# Fixed vectors in direct sums of representations on quotient modules

The module `Langlands.Representation.Smooth.QuotientDirectSumFixedVectors` contains one instance
and one definition, in the namespace `Langlands`. It proves nothing beyond the type-correctness
of its two declarations.

## Why it is needed

Let `R` be a ring, `ι` a type, and for each `i : ι` let `p i` be a submodule of an `R`-module
`M i`. Mathlib gives the quotient `M i ⧸ p i` two compatible structures:
`Submodule.Quotient.addCommMonoid (p i)` and `Submodule.Quotient.addCommGroup (p i)`. Instance
search for `AddCommMonoid (M i ⧸ p i)` finds the first, so the direct sum `⨁ i, M i ⧸ p i`
(Mathlib's `DirectSum`, which takes the summands' additive monoid structures as an argument)
and `Representation.directSum` of representations on the `M i ⧸ p i` are built from
`Submodule.Quotient.addCommMonoid`. Mathlib's additive group structure
`DirectSum.instAddCommGroup` is stated for summands whose additive monoid structure is
`AddCommGroup.toAddCommMonoid` of an additive group structure, and instance search does not see
through `Submodule.Quotient.addCommMonoid` to an additive group. So without this module there is
no additive group structure on that direct sum, and `Langlands.fixedVectors`, which needs one,
cannot be applied to such a direct sum of representations.

This is the situation of the relative Lie algebra cohomology spaces of the Library, which are
quotients of cocycles by coboundaries (`HarishChandraPair.cohomology`), for example the
representations `automorphicCharacterCohomologyAction` of
`Langlands.Shimura.Unitary.SimilitudeAutomorphicCharacterCohomology`.

## `quotientDirectSumAddCommGroup`

`quotientDirectSumAddCommGroup p : AddCommGroup (⨁ i, M i ⧸ p i)` is an instance, for `R` a
ring and `p i` submodules of the `R`-modules `M i`. Its addition, zero and natural-number
multiples are those of the direct sum of the additive monoids
`Submodule.Quotient.addCommMonoid (p i)` (`DirectSum.instAddCommMonoid`), so its underlying
additive monoid is the one used by `Representation.directSum`; its negation, subtraction and
integer multiples are those of `DirectSum.instAddCommGroup` for the quotient groups
`Submodule.Quotient.addCommGroup (p i)`. The two structures agree on the common operations, and
Lean checks this when it elaborates the instance.

## `quotientDirectSumFixedVectors`

For a commutative ring `R`, a group `G`, submodules `p i` of `R`-modules `M i`, representations
`σ i : Representation R G (M i ⧸ p i)` and a subgroup `H` of `G`,

`quotientDirectSumFixedVectors σ H : Submodule R (⨁ i, M i ⧸ p i)`

is `fixedVectors (Representation.directSum σ) H`, the submodule of vectors of the direct-sum
representation fixed by every element of `H`, formed with the additive group structure
`quotientDirectSumAddCommGroup p`. It is an abbreviation, so the instances of the Library for
`fixedVectors ρ H`, such as the module structure over `LevelHeckeAlgebra R H`, apply to it.

The definition passes the additive group structure explicitly. For the family
`fun χ => automorphicCharacterCohomologyAction … χ … i`, the term
`fixedVectors (Representation.directSum σ) H` written directly is rejected by Lean's elaborator
(it does not find the additive group structure while unifying the type of the representation),
even with the instance above available, while `quotientDirectSumFixedVectors σ H` elaborates.
