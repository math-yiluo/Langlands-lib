# Determinants of norm-bounded endomorphisms over a nonarchimedean local field

Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField F`). Its norm is the one
given by `LocalGalois.localNormedField F`. Write `|·|_F` for the normalized absolute value
`LocalField.residueNormalizedAbsoluteValue F`, under which a uniformizer has absolute value
`q⁻¹`. Let `V` be a finite-dimensional normed `F`-space and `T` an `F`-linear endomorphism of
`V`.

- `residueNormalizedAbsoluteValue_det_le_one`: if `‖T x‖ ≤ ‖x‖` for all `x`, then
  `|det T|_F ≤ 1`.
- `residueNormalizedAbsoluteValue_det_le`: if `‖T x‖ ≤ ‖c‖ ‖x‖` for all `x`, with `c ≠ 0` in
  `F`, then `|det T|_F ≤ |c|_F^(dim V)`.
- `residueNormalizedAbsoluteValue_det_le_max`: under the same hypothesis and `dim V ≤ D`,
  `|det T|_F ≤ max(1, |c|_F)^D`. This version is uniform over the invariant subspaces of a
  space of dimension at most `D`.

## Proof

The first bound is proved by measuring a ball. If `det T = 0` there is nothing to prove.
Otherwise `T` is a linear automorphism `e`. Give `V` its Borel σ-algebra and an additive Haar
measure `μ`. The closed unit ball `B` is compact with nonempty interior, so
`0 < μ(B) < ∞`. The hypothesis gives `B ⊆ e⁻¹(B)`. By the Library's `map_linearEquiv_addHaar`,
`e_* μ` is `μ` multiplied by the inverse of the Haar modulus of `det e`. Therefore
`μ(B) ≤ μ(e⁻¹ B) = χ(det e)⁻¹ μ(B)`, so the modulus `χ(det e)` is at most `1`. By
`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue` this modulus is
`|det T|_F`.

The second bound applies the first to `c⁻¹ T` and uses
`det(c⁻¹ T) = c^(-dim V) det T`. The third bound follows from the second by monotonicity of
powers.
