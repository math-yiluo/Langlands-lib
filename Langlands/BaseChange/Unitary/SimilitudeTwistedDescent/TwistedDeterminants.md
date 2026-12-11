# Twisted determinants on the strictly upper blocks

Let `D` be an unramified similitude datum over `F`, with cyclic étale algebra `L`, generator
`σ` of order `d`, base matrix algebra `R_F` and upper matrix algebra `R_L`. Let `θ` be the
generator acting entrywise on `R_L` (`D.matrixAction`) and on its units (`D.ambientAction`). Let
`P` be a standard Levi shape of the base model, `PL = D.upperLeviShape P` its scalar extension,
and `π_F`, `π_L` the projections onto the strictly upper blocks (`ringUpperProj`).

The descent of twisted orbital integrals to a standard Levi (Labesse, Astérisque 257 (1999))
compares a twisted Jacobian and a modulus over `L` with the Jacobian and the modulus over
`F` of a norm. This module proves the two determinant identities behind that comparison. Both
determinants are taken over `F` on the whole matrix algebra, of operators that act through the
projection onto the strictly upper blocks. The determinants on the strictly upper blocks
themselves follow by `det_comp_proj_add_eq` and `det_id_sub_comp_proj_eq` of the module
`Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.RingUpperProjection`.

## Ordered norms of inverses

For a group automorphism `σ` of a group `A`, `orderedNorm σ m x = x σ(x) ⋯ σ^(m-1)(x)`
(Library).

- `orderedNorm_succ_left`: `orderedNorm σ (m + 1) x = x · σ(orderedNorm σ m x)`.
- `orderedNorm_inv_inv`: `orderedNorm σ⁻¹ (m + 1) x⁻¹ = (σ^(-m)(orderedNorm σ (m + 1) x))⁻¹`,
  by induction on `m`.
- `orderedNorm_inv_inv_of_pow_eq_one`: if `σ^d = 1` and `0 < d`, then
  `orderedNorm σ⁻¹ d x⁻¹ = x⁻¹ (orderedNorm σ d x)⁻¹ x`. Here `σ^(-(d-1)) = σ`, and
  `σ(orderedNorm σ d x) = x⁻¹ (orderedNorm σ d x) x` by the Library's `apply_orderedNorm`.

## Conjugation on the strictly upper blocks

For a similitude model `C` over a commutative ring `S` and a standard Levi shape `P`:

- `ringDiagUnits P`: the subgroup of units `g` with `g` and `g⁻¹` block diagonal
  (`mem_ringDiagUnits`). It contains the matrices of standard Levi elements
  (`matrixUnit_mem_ringDiagUnits`). `one_mem_ringDiagBlocks` and `mul_mem_ringDiagBlocks`
  show that block-diagonal matrices are closed under products.
- `ringConjEquiv g`: conjugation `Y ↦ g Y g⁻¹` as a linear equivalence, with inverse
  conjugation by `g⁻¹`. By `det_ringConjLinear_conj` (from `LinearMap.det_conj`), conjugating
  an endomorphism by it does not change the determinant.
- `ringUpperConj P g = Ad(g) ∘ π` and `ringUpperConjExtend P g = Ad(g) ∘ π + (1 - π)`.
  For `h` block diagonal, `Ad(h)` commutes with `π` (`ringConjLinear_ringUpperProj_of_mem`)
  and `π` is idempotent (`ringUpperProj_ringUpperProj`). Hence
  `ringUpperConj P (g h) = ringUpperConj P g ∘ ringUpperConj P h` (`ringUpperConj_mul`), and the
  same holds for `ringUpperConjExtend` (`ringUpperConjExtend_mul`). For `c` block diagonal both
  operators of `c⁻¹ x c` are the conjugates by `Ad(c)` of the operators of `x`
  (`ringUpperConj_conj`, `ringUpperConjExtend_conj`).

## The generator and the base change

- `coefficientAction_congr`: the coefficient action of the generator at a factor `w` depends
  only on the entries at the factors with the same source as `w`. The proof multiplies by the
  extension of the idempotent of the source factor, which the action fixes.
- `matrixAction_ringSupportProj` (and `matrixAction_symm_ringSupportProj`): `θ` and `θ⁻¹`
  commute with the projection onto positions that depend on a factor only through its source.
  Such supports are preserved (`matrixAction_mem_ringSupportSubmodule`,
  `matrixAction_symm_mem_ringSupportSubmodule`). For the scalar-extended shape this gives
  `matrixAction_ringUpperProj` and `matrixAction_symm_ringUpperProj`. It also shows that `θ`,
  `θ⁻¹` and their powers preserve `ringDiagUnits PL`
  (`ambientAction_mem_ringDiagUnits`, `ambientAction_inv_mem_ringDiagUnits`, and the `_pow_`
  versions), and so do ordered norms (`orderedNorm_mem_ringDiagUnits`).
- `matrixExtend_ringUpperProj`: `matrixExtend (π_F X) = π_L (matrixExtend X)`;
  `matrixExtend_ringConjLinear`: `matrixExtend (g X g⁻¹) = ĝ (matrixExtend X) ĝ⁻¹` with
  `ĝ = D.ambientExtend g`.
- `matrixActionLinearEquiv`: `θ` as an `F`-linear equivalence of `R_L`.

## The twisted Jacobian determinant

Hypotheses: `y` and `c` are units of `R_L` in `ringDiagUnits PL`, `γ` is a unit of `R_F`, and
`orderedNorm θ d y = c⁻¹ γ̂ c`, with `γ̂ = D.ambientExtend γ`.

`det_id_sub_twistedUpper_eq`:

`det_F (1 - (Ad(y⁻¹) ∘ θ⁻¹) ∘ π_L) = det_F (1 - Ad(γ⁻¹) ∘ π_F)`,

on `R_L` on the left and on `R_F` on the right. Proof:

1. Since `θ⁻¹` commutes with `π_L`, the operator is `1 - E ∘ θ⁻¹` with the `L`-linear
   `E = ringUpperConj PL y⁻¹`.
2. `algebraMap F L` is injective, since `L` is nonzero. By
   `algebraMap_det_id_sub_comp_matrixActionSymm` of the module
   `Langlands.BaseChange.Unitary.SimilitudeTwistedDescent.BaseChangeBasis`, the image of the
   left side is `det (1 - A σ⁻¹(A) ⋯ σ^(-(d-1))(A))`, where `A` is the matrix of `E` in the
   generator-fixed basis.
3. In that basis, the matrix of `ringUpperConj PL (θ^(-i) h)` is the matrix of
   `ringUpperConj PL h` with `σ^(-i)` applied to its entries
   (`toMatrix_ringUpperConj_ambientAction_inv_pow`, from `toMatrix_matrixAction_conj`). By
   `ringUpperConj_mul`, the ordered product of matrices is therefore the matrix of
   `ringUpperConj PL (orderedNorm θ⁻¹ d y⁻¹)` (`list_prod_toMatrix_ringUpperConj`).
4. By `orderedNorm_inv_inv_of_pow_eq_one` (`θ^d = 1`, `D.ambientAction_period`) and the
   hypothesis, `orderedNorm θ⁻¹ d y⁻¹ = (c y)⁻¹ γ̂⁻¹ (c y)`. Since `c y` is block diagonal,
   `1 - ringUpperConj PL` of it is a conjugate of `1 - ringUpperConj PL γ̂⁻¹`, with the same
   determinant.
5. `1 - ringUpperConj PL γ̂⁻¹` extends `1 - Ad(γ⁻¹) ∘ π_F` along `matrixExtend`, so its
   `L`-determinant is the image of the `F`-determinant of the latter (`det_eq_algebraMap_det`).

## The modulus determinant

`det_ringUpperConjExtend_pow_eq`, under the same hypotheses:

`det_F (Ad(y) ∘ π_L + (1 - π_L))^d = det_F (Ad(γ) ∘ π_F + (1 - π_F))^d`.

Proof:

1. `ringUpperConjExtend PL (θ h)` is the conjugate of `ringUpperConjExtend PL h` by the
   `F`-linear `θ` (`ringUpperConjExtend_ambientAction`). Its `F`-determinant is therefore that of
   `h` (`det_ringUpperConjExtend_ambientAction_pow`).
2. By `ringUpperConjExtend_mul`, the `F`-determinant for `orderedNorm θ m y` is the `m`-th
   power of the `F`-determinant for `y` (`det_ringUpperConjExtend_orderedNorm`).
3. For `m = d`, the hypothesis gives `c⁻¹ γ̂ c`. The `F`-determinant is the norm of the
   `L`-determinant (`det_restrictScalars`). Conjugation by `c` does not change it, and the
   `L`-determinant for `γ̂` is the image of the `F`-determinant of `Ad(γ) ∘ π_F + (1 - π_F)`
   (`det_eq_algebraMap_det`). The norm of an element `x` of `F` is `x^d` (`norm_algebraMap`).
