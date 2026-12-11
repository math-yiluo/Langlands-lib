# A basis of the upper matrix algebra fixed by the generator

Let `D` be an unramified similitude datum over `F`, with cyclic étale algebra `L`, generator
`σ` of order `d = D.degree`, base model over `F` with matrix algebra `R_F` and upper model over
`L` with matrix algebra `R_L`. The field `D.coefficientExtend` extends coefficients
`M_F → M_L`, `D.matrixExtend : R_F → R_L` applies it entrywise, and `D.matrixAction` (written
`θ`) applies the coefficient action of the generator entrywise.

This module shows that `R_L` is the scalar extension of `R_F` along `F → L`, takes the
extension of an `F`-basis of `R_F` as an `L`-basis of `R_L`, and computes determinants in it.
The basis vectors are fixed by `θ`. Determinants of `θ`-twisted maps over `F` can then be
computed by matrices over `L`.

## Scalar structures

`R_L` is an `F`-module through `algebraMap F L` (`upperMatrixModule`, a local instance:
`c • X = algebraMap F L c • X`), and `F → L → R_L` is a scalar tower
(`upperMatrix_isScalarTower`). `R_F` is finite-dimensional over `F`
(`finiteDimensional_baseMatrix`, from `SimilitudeModel.finiteDimensional_matrixAlgebra` and the
degree-2 field `D.quadratic`).

## The scalar extension

- `coefficientExtendLinear`: `D.coefficientExtend` as an `F`-linear map `M_F → M_L`, using
  `D.coefficientExtend_scalar`.
- `tensorLinearEquiv`: the datum's `D.tensorCoordinates : L ⊗[F] M_F ≃+* M_L` is `L`-linear,
  by induction on tensors and `D.tensorCoordinates_tmul` (`s ⊗ m ↦ s · extend m`).
- `isBaseChange_coefficientExtend`: `M_L` is the base change of `M_F` along `F → L`
  (`IsBaseChange.of_equiv`, with `1 ⊗ m ↦ extend m`).
- `baseMatrixLinearEquiv` and `upperMatrixLinearEquiv` identify `R_F` and `R_L` with
  `n × n` arrays of coefficients, linearly over `F` and `L` (the entry of a scalar multiple is
  `ring_smul_entry`).
- `matrixExtendLinear`: `D.matrixExtend` as an `F`-linear map (`matrixExtendLinear_apply`).
- `isBaseChange_matrixExtend`: `R_L` is the base change of `R_F` along `F → L`. Base change
  commutes with finite products (`IsBaseChange.finitePow`, twice), and the array coordinates
  transport it (`IsBaseChange.iff_of_equiv_comm`).

## The basis

`upperBasis` is the base change of `Module.finBasis F R_F`
(`IsBaseChange.basis`), indexed by `Fin (finrank F R_F)`.

- `upperBasis_apply`: its `i`-th vector is `matrixExtend` of the `i`-th vector of the `F`-basis.
- `upperBasis_repr_matrixExtend`: the coordinates of `matrixExtend X` are the images in `L` of
  the coordinates of `X`.
- `free_upperMatrix`, `finite_upperMatrix`: `R_L` is free and finite over `L`;
  `finiteDimensional_upperMatrix`: `R_L` is finite-dimensional over `F`, since `L` is finite
  over `F` (`D.cyclic`).

## The generator on matrices

- `matrixAction_matrixExtend`: `θ` fixes extended matrices (`D.coefficientAction_extend`).
- `matrixAction_smul`: `θ (s • X) = σ(s) • θ X` (`D.coefficientAction_scalar`), and
  `matrixAction_symm_smul`: `θ⁻¹ (s • X) = σ⁻¹(s) • θ⁻¹ X`.
- `matrixActionSymmLinear`: `θ⁻¹` as an `F`-linear map of `R_L` (`σ` fixes `F`).
- `upperBasis_equivFun_matrixAction`: since `θ` fixes the basis vectors and is
  `σ`-semilinear, the coordinates of `θ X` are `σ` of the coordinates of `X`; similarly with
  `θ⁻¹` and `σ⁻¹` (`upperBasis_equivFun_matrixAction_symm`).
- `toMatrix_matrixAction_conj`: if `g'` is the `L`-linear map `X ↦ θ⁻¹(g(θ X))`, then the
  matrix of `g'` in `upperBasis` is the matrix of `g` with `σ⁻¹` applied to each entry.

## Determinants

- `det_eq_algebraMap_det`: if an `L`-linear map `g` of `R_L` and an `F`-linear map `f` of
  `R_F` satisfy `g (matrixExtend X) = matrixExtend (f X)`, then
  `det_L g = algebraMap F L (det_F f)`. The matrix of `g` in `upperBasis` is the image of the
  matrix of `f` in the `F`-basis (`RingHom.map_det`).
- `det_restrictScalars`: for an `L`-linear map `g`, `det_F g = N_{L/F}(det_L g)`
  (`LinearMap.det_restrictScalars`).
- `norm_algebraMap`: `N_{L/F}(x) = x ^ d` for `x ∈ F` (`Algebra.norm_algebraMap`; the rank of
  `L` over `F` is `d` by `D.cyclic`).
- `isCyclicAlgebra_generator_symm`: `σ⁻¹` also makes `L` cyclic of degree `d`. The
  conditions on finiteness, rank and order carry over (`orderOf_inv`); the fixed elements of
  `σ⁻¹` are those of `σ`.
- `algebraMap_det_id_sub_comp_matrixActionSymm`: for an `L`-linear map `g` of `R_L` with
  matrix `A` in `upperBasis`,

  `algebraMap F L (det_F (1 - g ∘ θ⁻¹)) = det (1 - A σ⁻¹(A) ⋯ σ^{-(d-1)}(A))`,

  where `σ^{-i}(A)` is `A.map (σ⁻¹ ^ i)` and the product runs over `i = 0, …, d - 1` in this
  order. Through the `F`-linear coordinates `upperBasis.equivFun`, `g ∘ θ⁻¹` becomes `A`
  composed with `σ⁻¹` on each coordinate (`upperBasis_equivFun_matrixAction_symm`,
  `LinearMap.toMatrix_mulVec_repr`). `LinearMap.det_conj` keeps the determinant, and
  `IsCyclicAlgebra.det_semilinearDefect` of the module
  `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.CyclicEtale`, applied to `σ⁻¹`,
  evaluates it.
