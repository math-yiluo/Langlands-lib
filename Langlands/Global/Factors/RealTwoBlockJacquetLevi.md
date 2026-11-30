# Continued Jacquet coefficients on the two-block Levi subgroup

Module `Langlands.Global.Factors.RealTwoBlockJacquetLevi`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. `IsCompactProfile p ψ` and `standardSection z ψ` are from `RealGodementCompactProfile`.
`canonicalJacquetMap a p z` and `canonicalJacquetFamily` are from
`RealGodementCanonicalCoefficient`: the analytically continued Jacquet integral of a real principal
series, entire in the exponents.

## One block

- `compactProfiles p`: the compact profiles of parities `p` on `O(n+1)` form a submodule.
  `isCompactProfile_translate`: right translates of profiles are profiles.
- `blockMap a p z ψ`: the canonical Jacquet coefficient of the standard section of the profile `ψ`
  with exponents `z`. It is `0` if `ψ` is not a profile. `blockMap_eq_family` identifies it with
  `canonicalJacquetFamily`. It is linear on profiles (`blockMap_add`, `blockMap_smul`,
  `blockLinear`, `blockMap_sum`).
- `standardSection_translate`, `blockMap_translate`: right translation of the profile by `κ`
  translates the standard section and its coefficient on the right by `κ`. This is the
  orthogonal equivariance of the canonical map (`realGodementCanonicalModel`).
- `contMDiff_blockMap`, `continuous_blockMap`: the coefficients are smooth.

## Two blocks

- `IsLeviProfile p₁ p₂ χ`: a function on `O(r+1) × O(t+1)` whose slices in each variable are compact
  profiles, and whose second slices span a finite-dimensional space. `rightSlices χ` is that span.
  `isLeviProfile_add`, `isLeviProfile_smul`, `isLeviProfile_zero` and the submodule `leviProfiles`
  record the linear structure.
- `exists_decomposition`: by `finiteSubspaceInterpolation`, there are points `y_j` and profiles
  `e_j ∈ rightSlices χ` with `χ(κ₁, κ₂) = Σ_j χ(κ₁, y_j) e_j(κ₂)`.
- `leviMap a p₁ p₂ z₁ z₂ χ m₁ m₂` is computed in two steps. First take the coefficient of the second
  block of `χ(κ₁, ·)` and evaluate it at `m₂`; this gives a function of `κ₁`. Then take the
  coefficient of the first block of that function and evaluate it at `m₁`. `isCompactProfile_inner`
  shows that the function of `κ₁` is a profile. `leviMap_eq_sum` gives
  `leviMap χ m₁ m₂ = Σ_j blockMap(χ(·, y_j))(m₁) · blockMap(e_j)(m₂)`.
- `leviMap_translate`: right translation of the profile by `(κ₁', κ₂')` is right translation of the
  coefficient. `leviMap_add`, `leviMap_smul`, `leviMap_zero`, `leviMap_sum`: linearity in `χ`.
- `leviMap_mem_span`: suppose every first slice of `χ` lies in a space `S₁` and every second slice in
  `S₂`, and the block coefficients map `S₁` into `W₁` and `S₂` into `W₂`. Then `(m₁, m₂) ↦ leviMap χ m₁ m₂`
  lies in the span of the products `W₁(m₁) W₂(m₂)`.

The module builds, on compact pictures, the Whittaker functional of the Levi subgroup blockwise from
the canonical continued Jacquet integrals of the two general linear groups. Its content is internal
to the formalization of the local two-block Jacquet integral.
