# Highest weights of finite-dimensional representations of `𝔤𝔩_{m+1}(ℂ)` are dominant

The module `Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignDominance` proves that
if a finite-dimensional representation `ξ` of the Lie algebra `HarrisUnitaryLieAlgebra (m + 1) Unit`
(`𝔤𝔩_{m+1}(ℂ)`) has a highest weight vector of weight `κ` in the sense of
`IsHarrisUnitaryHighestWeight` (killed by the strictly upper triangular matrices, with the diagonal
acting by `κ`), then `κ` is decreasing.

## Results

- `matrixUnit a b`: the matrix unit `E_{ab}`, with `matrixUnit_mul_same` and `matrixUnit_mul_of_ne`.
- `isSl2Triple_matrixUnit`: for `a ≠ b`, `(E_{aa} - E_{bb}, E_{ab}, E_{ba})` is an `𝔰𝔩₂`-triple
  (`IsSl2Triple` of Mathlib).
- `antitone_of_isHarrisUnitaryHighestWeight ξ κ hξ : Antitone κ`.

## Proof

For consecutive indices `a = i < b = i + 1`, the highest weight vector `v` is killed by `E_{ab}`
and is an eigenvector of `E_{aa} - E_{bb}` with eigenvalue `κ_a - κ_b`. So it is a primitive vector
of the `𝔰𝔩₂`-triple `isSl2Triple_matrixUnit` in the finite-dimensional module `W`, and Mathlib's
`IsSl2Triple.HasPrimitiveVectorWith.exists_nat` shows that the eigenvalue is a natural number.
Hence `κ_b ≤ κ_a`.

## Sources

This is the standard dominance of highest weights of finite-dimensional representations, obtained
from the representation theory of `𝔰𝔩₂` as formalized in Mathlib (`Mathlib.Algebra.Lie.Sl2`). It is
used to apply the holomorphic model of highest weight `κ` (module `SignModel`), which requires `κ`
decreasing.
