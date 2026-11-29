# `G(F)/G(F)^0 ≅ ℤ` for KP building data of `GL_N`

Module `Langlands.Geometry.Building.DepthZero.GeneralLinear.DeterminantOrder`, namespace
`Langlands.Geometry.Building.GeneralLinearParahoric`.

Take a nonarchimedean local field `F` and building data `D : KPBuildingDatum` of `G = GL_N`
over `F` satisfying `D.SatisfiesGroupAxioms`. Then the zero subgroup `G(F)^0` of
Kaletha–Prasad Definition 2.6.23 (`D.base.zeroSubgroup`) is the kernel of
`g ↦ ord_F(det g)`. For `N ≥ 1` this homomorphism is onto `ℤ`, so
`G(F)/G(F)^0 ≅ ℤ`. This is KP 15.1.33 for `GL(X)`: there `G(k)^0 = G(k)^1` is the
subgroup of matrices whose determinant is a unit.

Here `ord_F = Plancherel.fieldOrderUnits F : Fˣ →* Multiplicative ℤ` is the normalized
order of a unit, and `toMatrixGL` sends a rational point of `GL_N` to its invertible matrix.

## Declarations

- `fieldOrderUnits_eq_one_iff`: a unit `a` has order zero exactly when its valuation is one
  (`Plancherel.fieldOrderUnits_ker`, `Valuation.mem_unitGroup_iff`).
- `mem_zeroSubgroup_of_valuation_det_eq_one_of_diagonal`: take parahoric building data `P`, an
  isomorphism `σ` of its split torus with the diagonal split torus, and an automorphism `f`
  of `GL_N` with `P.i ≫ f = σ ≫ diagTorus`. If the transported data `P.basedTransport σ f h`
  satisfy the apartment axioms, every point whose determinant has valuation one lies in
  their `G(F)^0`.
- `mem_zeroSubgroup_of_valuation_det_eq_one`: the same for `D.base`, when `D` satisfies the
  one-group axioms.
- `mem_zeroSubgroup_iff_valuation_det_eq_one`: **`g ∈ D.base.zeroSubgroup` if and only if
  `det g` has valuation one.**
- `detOrder F N`: the homomorphism `g ↦ ord_F(det g)` from the rational points of `GL_N` to
  `Multiplicative ℤ`. `detOrder_apply` unfolds it.
- `ker_detOrder`: **`(detOrder F N).ker = D.base.zeroSubgroup`.**
- `detOrder_surjective`: for `N ≥ 1`, `detOrder F N` is surjective.
- `zeroSubgroupQuotientEquiv D hD hN`: **the isomorphism
  `G(F)/D.base.zeroSubgroup ≃* Multiplicative ℤ`** induced by `detOrder F N`. Its group
  structure is the quotient by the normal subgroup `D.base.zeroSubgroup`
  (`ParahoricBuildingData.normal_zeroSubgroup`). `zeroSubgroupQuotientEquiv_mk` says that it
  sends the class of `g` to `detOrder F N g`.

## Proofs

`mem_zeroSubgroup_of_valuation_det_eq_one_of_diagonal` has the same proof as
`rationalCommonNormKernel_le_zeroSubgroup_of_diagonal` (module
`Langlands.Geometry.Building.DepthZero.GeneralLinear.ZeroSubgroup`). The hypothesis there is
`g ∈ G(F)^1`; here it is the valuation of `det g` directly. The image `H` of `G(F)^0` in
`GL_N(F)` is normal. For `N ≥ 2` it contains `SL_N(F)` (`specialLinear_le_of_normal`,
`exists_transvectionGL_mem_zeroSubgroup`); for `N = 1` the group `SL_1(F)` is trivial; for
`N = 0` the whole group is trivial. Write `g = M · diag(det g, 1, …, 1)` with `M ∈ SL_N(F)`
(`eq_toGL_mul_diagGL`). The diagonal factor has entries of valuation one, so it lies in `H`
(`diagGL_mem_zeroSubgroup`).

`mem_zeroSubgroup_of_valuation_det_eq_one` transports `D` along conjugation by an element
that carries its maximal split torus to the diagonal torus (`maximalSplitTorusConjugacy`,
`KPBuildingDatum.SatisfiesGroupAxioms.basedTransport`), as in
`rationalCommonNormKernel_le_zeroSubgroup`. The zero subgroup does not change
(`ZeroSubgroupDatum.zeroSubgroup_eq_of_datum`).

`mem_zeroSubgroup_iff_valuation_det_eq_one`: the forward direction is
`ZeroSubgroupDatum.zeroSubgroup_le_rationalCommonNormKernel` followed by
`valuation_det_eq_one`.

`ker_detOrder` combines `fieldOrderUnits_eq_one_iff` with
`mem_zeroSubgroup_iff_valuation_det_eq_one`. For `detOrder_surjective`, take a unit `a` of
order `m` (`Plancherel.fieldOrderUnits_surjective`); the point `diag(a, 1, …, 1)` has
determinant `a` (`det_diagGL`, `Fintype.prod_pi_mulSingle'`). `zeroSubgroupQuotientEquiv` is
`QuotientGroup.quotientMulEquivOfEq` along `ker_detOrder`, composed with
`QuotientGroup.quotientKerEquivOfSurjective`.
