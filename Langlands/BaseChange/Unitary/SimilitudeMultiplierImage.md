# The multiplier image of unramified unitary similitude groups

The module `Langlands.BaseChange.Unitary.SimilitudeMultiplierImage` computes the image of
the multiplier map `SimilitudeModel.multiplier : C.G →* Sˣ` of a similitude model `C` over
a commutative topological ring `S`. The model has coefficient algebra
`M = ∏_w B_w` (`C.M`), coefficient conjugation `m ↦ m̄`
(`C.unitary.coefficientConjugation`) and the antidiagonal Hermitian form of rank `n`.

## Definitions

- `SimilitudeModel.coefficientNorm : C.Mˣ →* C.Mˣ` is the norm `m ↦ m · m̄` on the units of
  the coefficient algebra.
- `SimilitudeModel.normImage : Subgroup Sˣ` is the subgroup of the `t : Sˣ` whose scalar
  `C.scalar t` is a coefficient norm `m · m̄`, `m : C.Mˣ`. It is the preimage of the range
  of `coefficientNorm` under the scalar map on units, and `mem_normImage_iff` states this
  membership condition.
- `SimilitudeModel.diagonalUnits : (Fin n → C.Mˣ) →* C.H` sends a family of coefficient
  units to the diagonal matrix with these entries. Its components are computed by
  `diagonalUnits_apply`.

These definitions are derived. For an unramified unitary group of odd rank, the multiplier
of a similitude is a norm from the quadratic coefficient algebra. This is the multiplier
torus computation that enters the passage to groups with non-simply-connected derived group
in Kottwitz, *Base change for unit elements of Hecke algebras*, §4.

## Results

- `diagonalUnits_mem_similitudes`: a diagonal matrix with entries `d_k` satisfying
  `d_k · d̄_{n-1-k} = t` for all `k` is a similitude with multiplier `t` for the antidiagonal
  form.
- `mem_range_multiplier_of_middle`: `t` is a multiplier if `C.scalar t = m · m̄` holds for
  some unit `m` whenever there is a middle index `k = n - 1 - k`. The diagonal similitude
  has entry `t` before the middle, `m` at the middle and `1` after it.
- `normImage_le_range_multiplier`: every element of the norm image is a multiplier.
- `range_multiplier_eq_top_of_even`: for `n` even every `t : Sˣ` is a multiplier, because
  there is no middle index.
- `range_multiplier_le_normImage_of_odd` and `range_multiplier_eq_normImage_of_odd`: for
  `n = 2k + 1` the multipliers are exactly the norm image. The determinant `d` of a
  similitude with multiplier `t` satisfies `d · d̄ = t^n`, by the cocentre projection
  `SimilitudeModel.cocentreProjection`, so `t = m · m̄` for `m = d · t^(-k)`.
- `mem_normImage_iff_forall_fixed`: `t` lies in the norm image if and only if, at every
  factor `w` fixed by the index involution, `C.scalar t` at `w` is `y · c_w(y)` for a unit
  `y` of `B_w`, where `c_w` is `C.unitary.fixedConj w h`. On an exchanged pair `w ≠ w̄` the
  unit `m` can be taken to be the scalar of `t` at one index of the pair and `1` at the
  other.
- `coefficientConjugation_scalar`: scalars are fixed by the coefficient conjugation.
- `ringEquiv_cast_pi_apply`: transporting a coordinate of a dependent function along an
  equality of indices gives the coordinate at the other index.
