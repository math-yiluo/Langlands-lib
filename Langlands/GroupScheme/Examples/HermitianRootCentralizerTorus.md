# The centralizer of the split diagonal cocharacter of the weighted Hermitian `SU_3`

Let `L/k` be a separable quadratic extension. Let `G = HermitianRoot.SchemeModel.groupScheme k L H w hw`
be the special unitary group scheme of the Hermitian form on `L^3` with a hyperbolic plane and
middle coefficient `-(w () : L)` (middle index `Unit`; `HermitianRoot.gram` has middle entry
`-H.weight ()`), with its split diagonal cocharacter `t ↦ diag(t, 1, t⁻¹)`
(`HermitianRoot.SchemeModel.cocharacter`). This module shows that every representative of the
centralizer of that cocharacter is a torus. After base change to `L` and the splitting
`G_L ≅ SL_3` of `HermitianRoot.SchemeModel.splittingIso`, the centralizer becomes the diagonal
torus of `SL_3`.

The diagonal torus of `SL_3` is `SpecialLinear.diagonalTorus` with pivot the first index
`Sum.inl ()`. The cocharacter `unitCochar K` of this torus and its exponents `unitWeight`
(`1, 0, -1`) come from the module `Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots`.
The same module proves `baseChangeCocharacter_splittingIso`: the splitting carries the base
change of the cocharacter to `unitCochar L`.

## Statements

* `unitWeight_injective`: the exponents `1, 0, -1` at the three indices are pairwise distinct.
* `isRegularCocharacter_unitCochar K`: over any field `K`, `t ↦ diag(t, 1, t⁻¹)` is a regular
  cocharacter of the diagonal torus of `SL_3`, i.e. it pairs nontrivially with every root.
* `centralizer_unitCochar K`: the dynamic centralizer in `SL_3` of `t ↦ diag(t, 1, t⁻¹)` is the
  image of the diagonal torus.
* `baseChange_cocharacter_splittingIso`: the base change of the cocharacter of `G`, followed by
  the splitting, equals the identification `(G_m)_L ≅ G_m` of `Gm.baseChangeIso` followed by
  `unitCochar L` and the diagonal torus.
* `isRepresentedBy_range_diagonalTorus`: if `j : Z ⟶ G` represents the centralizer
  `torusCentralizer` of the cocharacter, then the base change of `j` followed by the splitting
  represents the image of the diagonal torus of `SL_3`.
* `centralizerSplitIso hj`: the resulting isomorphism of `Z_L` with the diagonal torus of
  `SL_3` (the split torus with character lattice `ℤ^2`).
* `centralizerSplitIso_hom_comp`: this isomorphism followed by the inclusion of the diagonal
  torus is the base change of `j` followed by the splitting.
* `isTorus_of_isRepresentedBy_torusCentralizer`: every such `Z` is a torus (`IsTorus`),
  split by `L`.

## Proofs

For regularity, every root of the diagonal torus of `SL_n` is a weight difference
`w(x) - w(y)` (`SpecialLinear.exists_coord_of_mem_roots`), with `x ≠ y` because roots are
nonzero. By `GeneralLinear.latticePairing_coord`, `cocharacterCoordEquiv_unitCochar` and
`sum_weightCoord_mul_unitCocharCoord`, its pairing with `unitCochar K` is
`unitWeight x - unitWeight y`, which is nonzero by `unitWeight_injective`. The centralizer
statement is `centralizer_comp_eq_range_of_isRegular`, applied to the connected reductive group
`SL_3` (`SpecialLinear.isConnectedReductive`) and its split maximal diagonal torus
(`SpecialLinear.isSplitTorus_diagonalTorus` and `SpecialLinear.isMaximalTorus_diagonalTorus`).

`baseChange_cocharacter_splittingIso` rewrites `baseChangeCocharacter_splittingIso` through
the definition of `baseChangeCocharacter` and cancels `Gm.baseChangeIso`.

For `isRepresentedBy_range_diagonalTorus`, the base change of a representative of the torus
centralizer represents the torus centralizer of the base-changed cocharacter
(`SubgroupFunctor.IsRepresentedBy.baseChange` and `torusCentralizer_baseChange`).
`SubgroupFunctor.IsRepresentedBy.torusCentralizer_of_iso_square` transports it along the
commutative square of `baseChange_cocharacter_splittingIso`. For a cocharacter the torus
centralizer is the dynamic centralizer (`torusCentralizer_gm_eq_dynamicCentralizer`), which is
the image of the diagonal torus by `centralizer_unitCochar L`.

`centralizerSplitIso` compares this representative with the diagonal torus, which represents
its own image because it is a closed subgroup (`SpecialLinear.isClosedSubgroup_diagonalTorus`
and `IsClosedSubgroup.isRepresentedBy_range`), by
`SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`. The torus statement follows from
`IsSplitTorus.of_iso` and `SpecialLinear.isSplitTorus_diagonalTorus`, with `L` as the
splitting field in the definition of `IsTorus`.

These are derived computations from existing Library results. They specialize the standard fact
that the centralizer of a regular cocharacter of a split maximal torus is that torus. Over
`L` the split diagonal torus of the quasi-split `SU_3` becomes a regular one-parameter subgroup
of the diagonal torus of `SL_3`.
