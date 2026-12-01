# Local terms over a decomposition of an open and closed part

Module `Langlands.Correspondence.Laumon.LocalTermDecomposition`, namespace
`Langlands.Henniart.Laumon`. It imports `Langlands.MathlibBase` and weil-conjectures'
`WeilConjectures.TraceFormula.LocalTerm`, and removes the instances
`CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as the trace-formula modules of
`Langlands.Correspondence.Laumon` do. [Lean source](LocalTermDecomposition.lean)

The local term `LT_B(α) = ∫_B j^* α` of a Borel–Moore section `α` of `X` along an open and closed
subscheme `j : B ⟶ X` proper over `k` (weil-conjectures' `BorelMooreSection.localTerm`) is
additive over decompositions of `B` into finitely many open and closed pieces. weil-conjectures
proves the case `B = X`, `BorelMooreSection.integral_eq_sum_localTerm`: if `X` is proper over
`Spec k` and is the disjoint union of finitely many open and closed subschemes `j_β : B_β ⟶ X`,
proper over `k`, then `∫_X α = Σ_β LT_{B_β}(α)` (its blueprint label
`theorem-proper-pushforward-lefschetz-verdier--3`). This module deduces the case of an arbitrary
open and closed part `B` from that one, and then specialises to the decomposition of a finite
discrete `B` into its points.

## Definitions

- `openSubOver X U` for `X : Over (Spec k)` and an open set `U` of `X.left`: the open subscheme
  `U` with structure morphism `U.ι ≫ X.hom`. `openSubOverι X U : openSubOver X U ⟶ X` is the
  inclusion, with underlying morphism `U.ι` (`openSubOverι_left`), an open immersion, and image
  `U` (`range_openSubOverι`).
- `optionPieces V B'` and `optionPiecesι v j'`, for `v : V ⟶ X` and a family `j' i : B' i ⟶ X`:
  the families indexed by `Option ι` that are `V`, `v` at `none` and `B' i`, `j' i` at `some i`.
  Instances transfer quasi-compactness and properness over `k`, and the open and closed
  immersion properties, from `V`, `v` and every `B' i`, `j' i` to every member.
- `singletonOpens y`: the open set `{y}` of a scheme `Y` whose underlying space is discrete
  (`DiscreteTopology Y`); `singletonOpensPoint b` is the point of `openSubOver B (singletonOpens b)`
  lying over `b`, and every point of that scheme is equal to it (`eq_singletonOpensPoint`).

## Results

- `isClosedImmersion_openSubOverι`, `quasiCompact_openSubOver_hom`, `isProper_openSubOver_hom`:
  if `U` is also closed, the inclusion is a closed immersion (an open immersion is a
  preimmersion, and its image is closed: Mathlib's `IsClosedImmersion.of_isPreimmersion`), so
  `openSubOver X U` is quasi-compact, respectively proper, over `k` when `X` is.
- `pairwise_disjoint_range_optionPiecesι`, `iUnion_range_optionPiecesι`: the images of the
  members of `optionPiecesι v j'` are pairwise disjoint when those of the `j' i` are and each is
  disjoint from that of `v`; their union is the union of the image of `v` and those of the `j' i`.
- **`localTerm_eq_sum_localTerm`.** Let `X` be proper over `Spec k`, `α` a Borel–Moore section
  of `X`, `j : B ⟶ X` with underlying morphism an open and a closed immersion and `B`
  quasi-compact and proper over `k`, and `j' i : B' i ⟶ X` (`i` in a finite type) of the same
  kind. If the images of the `j' i` are pairwise disjoint and their union is the image of `j`,
  then

  `α.localTerm j = Σ_i α.localTerm (j' i)`.

- Instances for a finite discrete `B`: `openSubOverι B (singletonOpens b)` is a closed
  immersion; `openSubOver B (singletonOpens b)` is quasi-compact, respectively proper, over `k`
  when `B` is; for `j : B ⟶ X` an open, respectively closed, immersion, so is
  `openSubOverι B (singletonOpens b) ≫ j`. Its image is `{j b}`
  (`range_openSubOverι_singletonOpens_comp`).
- **`localTerm_eq_sum_localTerm_singletonOpens`.** With `X`, `α`, `j : B ⟶ X` as above and the
  underlying space of `B` finite (`Fintype`) and discrete,

  `α.localTerm j = Σ_{b ∈ B} α.localTerm (openSubOverι B (singletonOpens b) ≫ j)`.

## Proofs

`localTerm_eq_sum_localTerm`. The image of `j` is open and closed in `X`, so its complement is
an open and closed set `V`, and `openSubOver X V` is proper over `k`. Apply
`BorelMooreSection.integral_eq_sum_localTerm` twice to `X`: once to the decomposition indexed by
`Option ι` with `openSubOverι X V` at `none` and `j' i` at `some i`, and once to the
decomposition indexed by `Option Unit` with `openSubOverι X V` at `none` and `j` at `some ()`.
Both are decompositions of `X`: the images of the `j' i` lie in the image of `j`, hence are
disjoint from `V`, and in each case the union of the images is `V ∪ (image of j) = X`. Expanding
both sums with `Fintype.sum_option` (and `Fintype.sum_unique` for `Unit`) gives

`LT_V(α) + Σ_i LT_{B' i}(α) = ∫_X α = LT_V(α) + LT_B(α)`,

and cancelling `LT_V(α)` gives the claim. The proof thus avoids comparing restrictions along a
composite `B' i ⟶ B ⟶ X` with restrictions along `B ⟶ X`.

`localTerm_eq_sum_localTerm_singletonOpens`. Apply `localTerm_eq_sum_localTerm` to the family
`openSubOverι B (singletonOpens b) ≫ j` indexed by the points `b` of `B`. Its images are the
singletons `{j b}`, pairwise disjoint because `j` is injective on points (an open embedding),
and their union is the image of `j` (Mathlib's `Set.iUnion_singleton_eq_range`).

## Assumptions

`#print axioms localTerm_eq_sum_localTerm_singletonOpens` lists only `propext`,
`Classical.choice` and `Quot.sound`. That theorem uses `localTerm_eq_sum_localTerm` and, through
it, weil-conjectures' `BorelMooreSection.integral_eq_sum_localTerm`, so neither of these rests on
`sorryAx` or another axiom.
