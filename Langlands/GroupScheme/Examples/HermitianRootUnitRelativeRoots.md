# Split rank, relative roots and non-splitness of the quasi-split `SU_3`

Module `Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots`.

Let `L/k` be a separable quadratic extension of fields, `H` a diagonal Hermitian form with one
middle coordinate (`Middle = Unit`) and unit weight `w`, and
`G = HermitianRoot.SchemeModel.groupScheme k L H w hw` the special unitary group of the
Hermitian form on `L³` given by the hyperbolic plane together with the middle line
`⟨-(w () : L)⟩`: the Gram matrix `HermitianRoot.gram H` has middle diagonal entry
`-H.weight () = -(w () : L)`. For `w () = 1` it is the matrix `J` displayed for the quasi-split
`SU_3` in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §2.7 (printed
pp. 108–109, `kaletha-prasad-2023-bruhat-tits-new-approach`). That section records that the
maximal split torus is the diagonal torus `t ↦ diag(t, 1, t⁻¹)`, of rank one, that
`Φ(S, G) = {±a, ±2a}`, and that
the absolute rank is two. The module proves these facts for the Library's model. Nothing here
depends on the base field being local.

## Results

- `HermitianMatrix.Form.two_mul_finrank_le_card` and `HermitianMatrix.Form.two_mul_wittIndex_le_card`:
  for a Hermitian form `H` (invertible Gram matrix) on `L^Idx`, every totally isotropic
  subspace `W` satisfies `2 · dim W ≤ |Idx|`, so `2 · H.wittIndex ≤ |Idx|`.
- `HermitianRoot.SchemeModel.splitRank_le_one`: `splitRank G ≤ 1`.
- `HermitianRoot.SchemeModel.mono_cocharacter`, `isClosedSubgroup_cocharacter` and
  `isMaximalSplitTorus_cocharacter`: the Library's diagonal cocharacter
  `HermitianRoot.SchemeModel.cocharacter k L H w hw : 𝔾ₘ → G`, `t ↦ diag(t, 1, t⁻¹)`, is a
  monomorphism, a closed subgroup, and a maximal split torus.
- `unitWeight`, `unitCocharCoord`, `unitCochar`, `sum_weightCoord_mul_unitCocharCoord`,
  `cocharacterCoordEquiv_unitCochar`, `torusWeights_unitCocharCoord` and
  `mem_roots_unitCochar_iff`: over any field `K`, the cocharacter `t ↦ diag(t, 1, t⁻¹)` of
  the diagonal torus of `SL₃` (the Library's `SpecialLinear.diagonalTorus` with pivot
  `Sum.inl ()`, of the cocharacter with coordinates `unitCocharCoord`) has as roots exactly
  the characters `t ↦ t^m` with `m ∈ {1, -1, 2, -2}`.
- `baseChangeCocharacter`, `baseChangePointsEquiv_baseChangeCocharacter`,
  `coefficientSplit_includeSections_fst` and `baseChangeCocharacter_splittingIso`: after
  extension of scalars to `L`, the Library's splitting `splittingIso : G_L ≅ SL₃` carries the
  base change of the diagonal cocharacter to `t ↦ diag(t, 1, t⁻¹)` in the diagonal torus.
- `gmEndEquiv_congr_baseChange`, `mem_relativeRoots_cocharacter_iff` and
  `relativeRoots_cocharacter`: `relativeRoots (cocharacter k L H w hw)` is
  `{a, -a, 2 • a, -(2 • a)}` for the identity character `a = 𝟙 𝔾ₘ`; equivalently, a
  character `χ` of `𝔾ₘ` is a relative root exactly when its exponent `gmEndEquiv k χ` is
  `±1` or `±2`.
- `not_isSplitTorus_of_isMaximalTorus`: for every maximal torus `j : T → G`, `T` is not a
  split torus.

## Proofs

*Witt index.* For a basis `b` of `W`, the `L`-linear map `Φ : L^Idx → L^{dim W}`,
`y ↦ (pairing (b i) y)_i`, vanishes on `W` because `W` is totally isotropic. It is
surjective: otherwise a nonzero linear form `f` vanishes on its range
(`Submodule.exists_le_ker_of_lt_top`); writing `f = ∑ aᵢ · (coordinate i)`, the vector
`x₀ = ∑ bar(aᵢ) • b i` satisfies `pairing x₀ y = 0` for all `y`, so `x₀ = 0` by
nondegeneracy (`Form.eq_zero_of_pairing_left`), all `aᵢ = 0` by linear independence of `b`,
and `f = 0`. Rank–nullity gives `|Idx| = dim W + dim ker Φ ≥ 2 dim W`.

*Split rank.* The Library's presentation `HermitianMatrix.SchemeModel.rootPresentation` of `G`
by the Hermitian form `HermitianMatrix.ofRoot H w hw` on `Index Unit`, reindexed to `Fin 3`,
supplies an injective, natural, form-preserving matrix representation on all test schemes.
The Library's `splitRank_le_wittIndex_of_matrixRepresentation` bounds `splitRank G` by the
Witt index of that form, which is at most `1` by the previous item since `2 · wittIndex ≤ 3`.

*Maximality.* The top-left entry of `diag(t, 1, t⁻¹)` over the tensor coefficients
recovers `t` (`includeSections_injective`), so the cocharacter is a monomorphism. A
monomorphism from a split torus to an affine group of finite type is a closed subgroup
(`IsSplitTorus.isClosedSubgroup_of_mono`; `G` is smooth by `smooth_groupScheme`). A split
subtorus `𝔾ₘ ≅ 𝔾ₘ^{PUnit}` (`splitTorus.gmIso`) whose rank `1` is at least `splitRank G` is
maximal (`IsSplitSubtorus.isMaximalSplitTorus_of_splitRank_le`).

*Roots in `SL₃`.* Write `χ(x)` for the weight coordinates of the diagonal torus of `SL₃` with
pivot `p = Sum.inl ()` (`weightCoord`). The cocharacter `unitCochar K` has coordinates `0` at
the middle index and `-1` at the last; its pairing with `χ(x)` is `unitWeight x`, which is
`1, 0, -1` at the three indices (`sum_weightCoord_val_mul`, `sum_weightCoord_pivot_mul`). By
the Library's `mem_roots_comp_iff`, the roots of the composite with `diagonalTorus p` are the
nonzero restrictions of the roots of the diagonal torus. Those roots are the characters
`χ(x) - χ(y)` with `x ≠ y` (`exists_coord_of_mem_roots`, `rootChar_mem_roots`), whose
restriction has exponent `unitWeight x - unitWeight y` (`latticePairing_rootChar`), ranging
over `±1, ±2`.

*Splitting.* The two cocharacters agree on every test point. On the left, the Library's
`splittingIso_hom_points` and `basePointsEquiv_apply` express the split matrix entrywise as
the first component of `coefficientSplit` applied to the entries of `diag(t, 1, t⁻¹)` over the
tensor coefficients. The first component of `coefficientSplit (1 ⊗ s)` is `s`
(`QuasiSplitUnitary.tensorSplit_tmul`). On the right, `pointsEquiv_diagonalTorus` and
`splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm` give the diagonal matrix of the
`torusWeights`, which are `t^{unitWeight x}` (`torusWeights_unitCocharCoord`).

*Relative roots.* As in the Library's proof for `U(1,1)`
(`Langlands.GroupScheme.Examples.QuasiSplitUnitaryRelativeRootsProof`): relative roots are
roots (`relativeRoots_eq_roots`). Root membership is preserved and reflected by base change to
`L` (`mem_roots_baseChange_iff`). The previous item and the identification
`Gm.commBaseChangeIso` transport the base-changed roots to the roots of
`t ↦ diag(t, 1, t⁻¹)` in `SL₃` (`roots_mem_of_transport_iff`). Base change keeps the exponent
of a character of `𝔾ₘ` (`gmEndEquiv_baseChange`). Finally `gmEndEquiv` is injective, and maps
`𝟙` to `1` (`gmEndEquiv_id`).

*Not split.* If `T` is split, say `T ≅ 𝔾ₘ^I`, then `T` is a closed split torus of `G`, so
`|I| ≤ splitRank G ≤ 1` (`card_le_splitRank`). Over an algebraic closure `K` of `k`, the base
change of `j` is still a maximal torus (`maximalTorusBaseChange`). Its composite with the
Library's `geometricSplittingIso : G_K ≅ SL₃` is conjugate to the diagonal torus
(`maximalTorusConjugacy`, `SpecialLinear.isMaximalTorus_diagonalTorus`). This gives
`𝔾ₘ^I ≅ 𝔾ₘ^{OffPivot p}` over `K`, hence `|I| = 2` (`splitTorus.card_eq_card_of_iso`), a
contradiction. The argument follows the Library's `QuasiSplitUnitary.notSplit`.

The lemma `mem_relativeRoots_cocharacter_iff` is compiled with
`backward.isDefEq.respectTransparency false`, which its use of the base-change identification
needs, as in the `U(1,1)` proof.
