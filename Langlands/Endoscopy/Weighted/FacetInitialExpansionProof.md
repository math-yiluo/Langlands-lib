# Common root words and Lie expansions for paired pinnings

This module proves `Langlands.Endoscopy.Weighted.Facet.PinnedExpansionStatement`
(stated in `Langlands.Endoscopy.Weighted.FacetInitial`) as the theorem
`Langlands.Endoscopy.Weighted.Facet.pinnedExpansion`.

Given pinned data `C` and `E` over two nonarchimedean local fields with the
same residue field `k`, a bijection `b` of their simple roots for which
`C.Matched E b` holds, and the conditions `WaldspurgerGood N (ringChar k)` and
`Module.finrank ℤ D.X ≤ N`, the theorem produces one system of words
`w : Words R` together with expansions `e : C.Expansion w` and
`e' : E.Expansion w` such that `e'.b = e.b.trans b`.

The proof chooses the words once, from the Levi coordinates of `C`, and builds
an expansion on each side with the same words. Only the field
`PinnedData.Matched.index` of the matching hypothesis is used: it shows that
the simple roots of `E`, reached through `b`, carry the same ambient indices as
those of `C`.

## Words

`reflectionWord l` is the product of the reflections `D.datum.reflection` of
the ambient datum along a list `l` of indices; the first entry acts last.

* `weight_reflectionWord` shows that the Levi coordinates `L.weight` carry
  `reflectionWord` of the indices `L.index j` to the product of the
  reflections of the split pinning along `l`. This follows from
  `LeviCoordinates.reflection` and `LeviCoordinates.conjugate_apply`.
* `exists_word` writes the ambient root of each root index `l₀` of the
  pinning as `reflectionWord` of a list of simple roots applied to the ambient
  root of a simple root. The proof uses induction on the root index with
  `RootPairing.Base.induction_reflect`, which requires the root pairing to be
  reduced. The negation step appends the simple root itself to the word, since
  `s_α(α) = -α`. The reflection step adds one letter, using
  `root_reflectionPerm`.
* `exists_words` chooses such a word for `L.index.symm a`, for every
  `a : S`. The base of the words is the image of the simple roots under
  `L.index`, and `b` is the inverse of that identification, so
  `L.index (b j) = j`. The words are expressed through the ambient datum `D`
  only. Because of this they serve on both sides.

## Simple lifts on weight spaces

* `braid` is a statement about groups. Let `A` and `B` be additive families
  satisfying the rank-one relation
  `A x * B y = B (v⁻¹ y) * D v * A (v⁻¹ x)` for every unit `v = 1 + x y`,
  and suppose `2` is a unit. Then
  `A 1 * B (-1) * A 1 = B (-1) * A 1 * B (-1)`. The proof applies the
  relation at `x = y = 1` and at `x = y = -1`, and uses `v⁻¹ + v⁻¹ = 1`.
* `gauss` restates `KostantRootMaps.relation` for scalar points.
* `simpleLift_eq`: when `(2 : k) ≠ 0`, the representative
  `KostantRootMaps.simpleLift` (positive, negative, positive) equals the
  constant point of `LocalSplitCell.weylPoint` (negative, positive, negative)
  of the two root maps.
* The Weyl point normalizes the torus (`KostantTransition.normalizes`), and
  `characterAut_latticeReflectionIso` identifies its action on characters
  with the reflection `p.rootDatum.reflection a`. By
  `IsNormalizingPoint.adjoint_mem_weightSpace`, a simple lift therefore
  carries the weight space of `χ` into the weight space of the reflected
  character (`simpleLift_mem_weightSpace`). Induction over the word gives the
  same statement for a product of simple lifts
  (`simpleLifts_mem_weightSpace`, and `simpleWord_mem_weightSpace` for
  letters indexed through a map to the simple roots).

## Two is nonzero

* `two_ne_zero_of_good`: if the ambient datum has a root, then `D.X` is
  nontrivial, so `1 ≤ finrank ℤ D.X ≤ N`. The condition `WaldspurgerGood`
  gives `N + 2 ≤ ringChar k`. If `(2 : k) = 0`, the characteristic would
  divide `2`, which is impossible.
* `two_ne_zero_closure` carries this to the separable closure of `F`. If
  `2 = 0` there, then `2 = 0` in `F`, hence in its ring of integers, and hence
  in `k` through the residue identification `FieldFrame.residue`. The argument
  is the one of the private lemma `lift_two` in
  `Langlands.Endoscopy.Weighted.AOnePairProof`.

## Toral coordinates

* `differential χ` is the differential at the identity of a character `χ` of
  the split torus: the dual-number part of the value of `χ` at a tangent
  vector. Its definition follows the private `differential` of
  `Langlands.Ngo.CameralWallRegular`. It is additive in `χ`
  (`differential_add`).
* `toralMap W` collects these differentials into a point of `ToralPoint D k`
  through a lattice identification `W`. For Levi coordinates `L`, the vector
  `z` is a toral tangent of `L.coordinates (toralMap L.weight z)`
  (`isToralTangent_toralMap`).
* `toralMap_bijective` proves injectivity by uniqueness of toral tangents on a
  split torus (`IsToralTangent.eq_of_isSplitTorus`), and surjectivity by
  existence (`exists_isToralTangent`). The resulting linear equivalence is
  `toralEquiv L`. Its inverse sends `X` to a toral tangent of
  `L.coordinates X` (`isToralTangent_toralEquiv_symm`).

## Weight decomposition

Let `p` be a split pinning and `L` Levi coordinates. Let `v a` be nonzero
vectors in the weight spaces of `L.weight (D.datum.root a)`.

* `combination` sends `(ξ, z)` to `dι(ξ) + ∑ z a • v a`, where `dι` is the
  differential `Lie.targetMapLinear` of the torus inclusion.
* `combination_injective`: the characters `0` and `L.weight (D.datum.root a)`
  are pairwise distinct, because roots are nonzero and the maps involved are
  injective. The image of `dι` lies in the weight space of `0`
  (`Lie.targetMap_mem_weightSpace_zero`). The independence of the weight
  spaces of a split torus (`isInternal_weightSpace_of_isSplitTorus`) forces
  every summand of a vanishing combination to vanish. Then `ξ = 0` because
  the inclusion is a closed immersion, so `dι` is injective
  (`Lie.targetMapLinear_injective`), and `z = 0` because the `v a` are
  nonzero.
* `finrank_combination`: both sides have the same dimension, by
  `finrank_lie_eq_torus_add_card` (applied to `p.isRootDatum`) and the bijection
  `L.index` between the roots and `S`.
* `decomposition` is the resulting linear equivalence
  (`LinearMap.linearEquivOfInjective`).

## The expansion at one pinning

`exists_expansion` builds an expansion at one pinning from words with
`L.index (b j) = j` and the ambient relation of `exists_words`, assuming that
`2` is nonzero in the separable closure. The construction keeps the given `b`.

* By `weight_reflectionWord` and `LeviCoordinates.root`, the weight of the
  root `a` is the product of reflections along the word, applied to the root
  of the starting simple root. `simpleWord_mem_weightSpace`, applied to the
  pinned root vector, then gives the field `mem`.
* The field `nonzero` holds because the adjoint action of a point is
  invertible, and pinned root vectors are nonzero
  (`rootVector_ne_zero`).
* `expand` is the composite of four linear equivalences:
  `toralEquiv.symm` on the first factor, `decomposition`,
  `Lie.kernelBaseChangeLinearEquiv`, and conjugation by `C.g`
  (`conjugateEquiv`, with inverse given by `C.g⁻¹`). The fields `toral` and
  `roots` then hold by construction.

## Both pinnings

In the proof, `bm` is the given bijection of simple roots, and `b` is the
bijection `w.base ≃ C.p.base.support` that comes with the words.
`pinnedExpansion` takes the words and `b` from `exists_words C.L`. The
condition `2 ≠ 0` comes from `two_ne_zero_of_good`, which uses the existence
of a root `a : R`, and is carried to both separable closures by
`two_ne_zero_closure`. `exists_expansion` gives `e` for `C` with `e.b = b`. For
`E` it is applied with the same words and the bijection `b.trans bm`:
`PinnedData.Matched.index` gives `E.L.index (bm (b j)) = C.L.index (b j) = j`.
The resulting `e'` satisfies `e'.b = b.trans bm = e.b.trans bm`.

The module only uses the axioms `propext`, `Classical.choice` and
`Quot.sound`. It sets finite raised limits for heartbeats and recursion depth.
