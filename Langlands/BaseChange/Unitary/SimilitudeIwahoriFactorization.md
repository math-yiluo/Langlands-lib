# Iwahori factorization for unramified unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeIwahoriFactorization` proves the Iwahori
factorization of the standard Iwahori subgroup `C.iwahori` of a similitude model
`C : SimilitudeModel S n` with respect to a standard Levi shape `P`. Here `C.iwahori` is
defined in `SimilitudeIwahori`. It consists of the elements of the hyperspecial subgroup
`C.K` whose coefficient matrices have all entries strictly below the diagonal in the maximal
ideal. This is the similitude-group form of the Iwahori factorization of Iwahori and
Matsumoto. It is the first condition of `Jacquet.IsIwahoriContraction`, used in
`SimilitudeIwahoriContraction`.

Notation: `R = C.unitary.R = ∀ w, Matrix (Fin n) (Fin n) (B w)` is the coefficient matrix
algebra, `x ↦ x*` its involution, `F k = C.addRadicalFiltration P k` the block height
filtration of `SimilitudeRadicalCayley` (`x ∈ F k` when an entry whose row block is fewer
than `k` steps above its column block vanishes), and `cb_w = (P.blocks w).coordinateBlock`.

## Main theorem

`iwahori_factor` (for `S` a Hausdorff topological ring and `n ≠ 0`): every `g ∈ C.iwahori`
is a product `g = l * m * u` with
`l ∈ C.iwahori ⊓ C.standardOppositeRadical P`, `m ∈ C.iwahori ⊓ C.standardLevi P` and
`u ∈ C.iwahori ⊓ C.standardRadical P`.

## Auxiliary results

- `IsNilpotentFiltration.units_inv_sub_one_mem`: in a ring with a nilpotent filtration, if
  `h` is a unit with `h - 1 ∈ F 1`, then `h⁻¹ - 1 ∈ F 1`. The proof writes `h⁻¹` as the
  finite geometric series in `1 - h`.
- `oppositeRadicalFiltration P k`, written `F⁻ k`, is the transposed filtration. It is
  nilpotent (`isNilpotentFiltration_oppositeRadicalFiltration`) and stable under the
  involution (`involution_mem_oppositeRadicalFiltration`). A matrix in `F 0 ∩ F⁻ 1` or in
  `F⁻ 0 ∩ F 1` vanishes (`eq_zero_of_mem_radicalFiltration_zero`,
  `eq_zero_of_mem_oppositeRadicalFiltration_zero`). Scalar matrices and `1` lie in `F 0`
  and in `F⁻ 0`.
- `mem_standardOppositeRadical_iff`: `g` lies in the opposite radical if and only if
  `g - 1 ∈ F⁻ 1`.
- `mem_standardLevi_of_offBlock_eq_zero`: a similitude whose coefficient matrices vanish
  outside the diagonal blocks lies in the standard Levi.
- `mul_involution_eq_one_of_lower`: let `x` be a similitude with multiplier `ν` and let `h`
  be a unit of `R` with `h - 1 ∈ F⁻ 1` and `h⁻¹ x ∈ F 0`. Then `h h* = 1`. Proof: put
  `a = h⁻¹`. Then `a a* - 1 ∈ F⁻ 1`. Also `a a* = ν⁻¹ (a x)(a x)*` because `x x* = ν`, and
  this lies in `F 0` because `F 0` is stable under products and under `*`. Hence
  `a a* - 1 ∈ F 0 ∩ F⁻ 1 = 0`, and so `h h* = 1`. `mul_involution_eq_one_of_upper` is the
  mirror statement, with `h - 1 ∈ F 1` and `x h⁻¹ ∈ F⁻ 0`.
- `integralUnits`, `integralMatrix` and their lemmas assemble integral component matrices
  into an element, or a unit, of `R`.
- `exists_componentLDU`: for `g ∈ C.iwahori` and each index `w`, the integral matrix of the
  `w`-component of `g` has unit determinant. Its entries below the diagonal blocks lie in
  the maximal ideal, because `cb_w` is monotone. So
  `GeneralLinear.exists_blockLDU_of_isUnit_det` of `ParahoricBlockElimination` factors it
  as `L D U`, with `L` and `U` of unit determinant.

## Proof of the main theorem

Combine the componentwise factorizations into units `lh = L`, `uh = U` of `R` and a matrix
`D`, so that `g = lh D uh` in `R`. The entry conditions give `lh - 1 ∈ F⁻ 1`, `lh ∈ F⁻ 0`,
`uh - 1 ∈ F 1`, `uh ∈ F 0`, and `D ∈ F 0 ∩ F⁻ 0`. Hence `lh⁻¹ g = D uh ∈ F 0` and
`g uh⁻¹ = lh D ∈ F⁻ 0`. By `mul_involution_eq_one_of_lower` and `..._of_upper`, `lh` and `uh`
are unitary, so `l = (lh, 1)` and `u = (uh, 1)` are similitudes with multiplier `1`. They lie
in `C.K` because `L`, `U` and their inverses are integral. They lie in `C.iwahori` because
their entries strictly below the diagonal are either in the maximal ideal (below the
diagonal blocks of `L`) or zero. They lie in the opposite radical and the radical by
`mem_standardOppositeRadical_iff` and `mem_standardRadical_iff`. Finally,
`m = l⁻¹ g u⁻¹ ∈ C.iwahori` has coefficient matrix `D`, which vanishes off the diagonal
blocks, so `m` lies in the standard Levi.
