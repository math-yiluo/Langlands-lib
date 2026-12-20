# Whittaker multiplicity one for generic tempered block induction

This module shows that, for blocks `π` of a block shape `B` of `N` that are irreducible and
tempered and carry a nonzero Whittaker functional `ω` on their tensor product (the
hypotheses of `Langlands.Endoscopy.GenericIntertwining.BlockModels.JacquetExistence`), at
every parameter `s` a nonzero standard Whittaker functional on the normalized induction
`induced F.canonicalTopologicalData B π s` vanishes only on the span of the relations
`u · f - χ(u) f`, `u` upper unipotent, `χ = entrywiseCharacter ψ.complex N`.

Mathematically this is uniqueness of Whittaker functionals on representations induced
from generic representations (Rodier's heredity theorem, as recorded in
Jacquet–Piatetski-Shapiro–Shalika, *Rankin–Selberg convolutions* (1983), §2.3): the space of
Whittaker functionals on the induced representation is one-dimensional when every block has
a one-dimensional space, and for an irreducible admissible representation of `GL_n(F)` that
space has dimension at most one. It is the input needed to apply the Library's analyticity
criterion `Langlands.NormalizedIntertwining.analyticAt_flatWhittaker`, whose hypothesis is
exactly the conclusion of `ker_le_relations`.

## Declarations

- `leviUnipotentSingle F B i u`: the element of `leviUpperUnipotent B` equal to the upper
  unipotent `u` in block `i` and to `1` in the other blocks.
- `leviWhittakerCharacter_single F B ψ i u`: the Levi Whittaker character
  `leviWhittakerCharacter B ψ.complex` takes the value
  `entrywiseCharacter ψ.complex (B.size i) u` there.
- `hasFunctional_block F B π ψ ω hω0 hω i`: if `ω ≠ 0` lies in
  `functionals (leviUpperUnipotent B) (leviWhittakerCharacter B ψ.complex) (leviTensor F.canonicalTopologicalData B π 0).representation`,
  then every block `π i` has a nonzero Whittaker functional for
  `entrywiseCharacter ψ.complex (B.size i)`.
- `isOfWhittakerType_induced F ψ t D A hA s`: for a block shape `D` of `t + 1` and blocks
  `A` that are irreducible, admissible and have a nonzero Whittaker functional,
  `induced F.canonicalTopologicalData D A s` is of Whittaker type
  (`RankinSelberg.IsOfWhittakerType t (standardCharacter ψ t)`): admissible, finitely
  generated, with Whittaker functional space linearly equivalent to `ℂ`.
- `nonempty_functionals_equiv F ψ B π hπ ω hω0 hω s`: for `B` of positive rank `t + 1`, under
  the hypotheses of `JacquetExistence`, the space
  `functionals (upperUnipotent (t + 1) F.Carrier) (entrywiseCharacter ψ.complex (t + 1)) (induced F.canonicalTopologicalData B π s).representation`
  is linearly equivalent to `ℂ`.
- `eq_zero_of_inducedEval_one F f h`: for a block shape of `0`, a section `f` of the
  induced representation with `inducedEval f 1 = 0` is zero, since `GL_0(F)` is trivial.
- `ker_le_relations F B π ψ hπ ω hω0 hω s L hL`: under the hypotheses of
  `JacquetExistence`, every `L` in the standard Whittaker functional space of
  `induced F.canonicalTopologicalData B π s` with `L ≠ 0` satisfies
  `LinearMap.ker L ≤ relations (induced F.canonicalTopologicalData B π s).representation (upperUnipotent N F.Carrier) (entrywiseCharacter ψ.complex N)`.

## Proofs

**`hasFunctional_block`.** Pure tensors span the tensor product
(`PiTensorProduct.ext`), so `ω` is nonzero on some pure tensor `⊗_j v_j`. The functional
`ℓ(x) = ω(⊗_j v'_j)`, with `v'` equal to `v` except `v'_i = x`, is linear and satisfies
`ℓ(v_i) ≠ 0`. For `u` upper unipotent in block `i`, the Levi tensor representation at
parameter `0` sends `⊗_j v'_j` to the same pure tensor with `x` replaced by `π_i(u) x`: on block `i`
the parameter-`0` twist is trivial (`TemperedStrict.twistedBlocks_zero_representation`), and the other
blocks are acted on by `1`. Equivariance of `ω` under `leviUnipotentSingle F B i u` and
`leviWhittakerCharacter_single` give `ℓ(π_i(u) x) = χ_i(u) ℓ(x)`.

**`isOfWhittakerType_induced`.** All block sizes are positive, so after writing the
sizes as `d i + 1` the shape is `RankinSelberg.succBlockShape d _` and `induced` is
`F.canonicalNormalizedProductInduced` of the twisted blocks. The Library theorem
`RankinSelberg.normalizedProductWhittakerType` (normalized induction preserves Whittaker
type) reduces the claim to each twisted block. An irreducible admissible block with a nonzero
functional for `standardCharacter ψ (d i)`, which is `entrywiseCharacter ψ.complex (d i + 1)`
(`entrywiseCharacter_eq_standardCharacter`), is generic, hence of Whittaker type by
`RankinSelberg.isOfWhittakerType_of_isGeneric`. Since `|det|^{s_i}` has open kernel and is
trivial on unipotent elements (`RankinSelberg.determinantComplexPower_upperUnipotent`), the
twist keeps Whittaker type (`RankinSelberg.isOfWhittakerType_twist_iff`).

**`nonempty_functionals_equiv`.** Tempered blocks are admissible
(`IsTempered.isAdmissible`), and `hasFunctional_block` supplies the block functionals, so
`isOfWhittakerType_induced` applies.

**`ker_le_relations`.** In positive rank this is the Library lemma
`NormalizedIntertwining.functionalKernel_le_relations` with the equivalence of
`nonempty_functionals_equiv`. In rank `0` the block shape has no blocks, the block tensor is
`ℂ` (`PiTensorProduct.isEmptyEquiv`), and by `eq_zero_of_inducedEval_one` the
induced space embeds into `ℂ` by evaluation at `1`. Hence it is spanned by any section
`w` with `L w ≠ 0`, so `L v = 0` forces `v = 0`.
