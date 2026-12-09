# Stabilized two-block Jacquet integrals are values of the extended functional

Let `π₁`, `π₂` be smooth representations of `GL_(m+1)(F)` and `GL_(n+1)(F)` with Whittaker
functionals `ℓ₁`, `ℓ₂`, and consider the two-block induction `twoBlockInduced F m n π₁ π₂`.
The cell vectors (`twoBlockCellSubmodule`) are the vectors whose restriction to the open
cell has compact support. On them the scalar Jacquet integral of
`pairFunctional ℓ₁ ℓ₂` is an ordinary integral.

## Results

- `twoBlockCell_hasJacquetIntegral`: on a cell vector the Jacquet integrand is integrable
  with compact support, so its stabilized integral (`Shahidi.HasJacquetIntegral`) is the
  Bochner integral.
- `exists_twoBlockCell_integral_eq_one`: if `ℓ₁` and `ℓ₂` are nonzero, some cell vector
  has Jacquet integral one. It is built from a normalized cutoff on the cell and vectors
  where `ℓ₁` and `ℓ₂` take the value one.
- `hasJacquetIntegral_eq_of_cell`: assume the induction is of Whittaker type (its
  Whittaker functionals form a line) and `ℓ₁`, `ℓ₂` are nonzero. Let `J` be a Whittaker
  functional of the induction that agrees with the Jacquet integral on cell vectors. Then
  every stabilized Jacquet integral is the value of `J`: if the integral of `f` stabilizes
  to `w`, then `w = J f`.

## Proof of the last result

The relation "the Jacquet integral of `f` stabilizes to `w`" is closed under linear
combinations. It is covariant under the upper unipotent group for the standard character
(module `Shahidi/StableJacquetCovariance`), and single-valued. The cell vectors and the
character relations span the induction, by the line of Whittaker functionals. Then
`eq_of_characterAverage_value` (module `Jacquet/CharacterAverageValue`) gives `w = J f`.

## Origin

This is the uniqueness argument behind Shahidi's definition of the Jacquet functional as a
stabilized integral (Shahidi 1984, printed pages 72 and 78). A covariant functional is
determined by its values on vectors supported in the open cell.
