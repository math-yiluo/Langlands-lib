# Single tame roots of the uniformizer over the maximal unramified extension

Module `Langlands.Endoscopy.Weighted.TameRootStage`.

Notation: `F` is a nonarchimedean local field, `Ω = SeparableClosure F`,
`U = inertiaFixedField F` the maximal unramified extension inside `Ω`,
`O = fixedFieldIntegers F` its valuation ring, `A : FieldFrame k F` residue
coordinates `𝓀[F] ≃ k` together with a uniformizer `ϖ = A.uniformizer` of
order one, and `B : TameFrame A` a compatible system of roots
`ϖ_e = B.root e` with `ϖ_e ^ e = ϖ` for `e` prime to `p = ringChar k`.

## Roots of unity of order prime to `p`

These are the standard facts on roots of unity of order prime to the residue
characteristic in a henselian local ring.

- `isUnit_natCast_fixedFieldIntegers`: if the residue characteristic of `F`
  does not divide `n`, then `n` is a unit of `O`; proof: the residue field of
  `O` is an extension of `𝓀[F]`, so has the same characteristic.
- `FieldFrame.ringChar_residue`, `FieldFrame.isUnit_natCast`: the same with the
  characteristic of `k`, transported through `A.residue`.
- `mem_inertiaFixedField_of_pow_eq_one`: if `n` is a unit of `O` and
  `x ∈ Ω` satisfies `x ^ n = 1`, then `x ∈ U`. This is
  `Langlands.Geometry.Building.mem_inertiaFixedField_of_pow_eq_one_of_isUnit`
  after mapping the unit into the integers of `Ω`.
- `fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq`: two `n`-th roots of unity of `O` with the
  same residue are equal when `n` is a unit of `O`
  (`Langlands.LocalGalois.Separable.eq_of_pow_eq_one_of_sub_mem`).
- `exists_pow_eq_one_residue_eq`: when `n` is a unit of `O`, every `n`-th root
  of unity of the residue field of `O` is the residue of an `n`-th root of unity
  of `O`. The proof applies Hensel's lemma (`HenselianLocalRing.is_henselian`,
  with `O` henselian by `fixedFieldIntegersIsHenselian`) to `X ^ n - 1` at any
  lift `a₀`; the derivative `n a₀ ^ (n - 1)` is a unit since `a₀` has nonzero
  residue.

## The polynomial `X ^ n - ϖ`

- `FieldFrame.baseUniformizer_ne_zero`: `ϖ ≠ 0`, since `ord ϖ = 1 ≠ ⊤`.
- `FieldFrame.integerUniformizer`, `FieldFrame.irreducible_integerUniformizer`:
  `ϖ` as an element of the valuation ring `𝒪[F]`, and it is irreducible there
  (its order is one, and an integer of positive order has order at least one).
- `FieldFrame.maximalIdeal_fixedFieldIntegers_eq`: `ϖ` generates the maximal
  ideal of `O` (`UnramifiedCompletion.maximalIdeal_before_eq_span_uniformizer`).
- `FieldFrame.irreducible_X_pow_sub_C`: for `n ≠ 0`, `X ^ n - ϖ` is irreducible
  in `U[X]`. The polynomial `X ^ n - ϖ ∈ O[X]` is Eisenstein at the maximal ideal
  of the discrete valuation ring `O`, hence irreducible over `O`, and, being
  monic, over its fraction field `U` by Gauss's lemma. The proof follows
  `Langlands.Geometry.Building.irreducible_X_pow_sub_C_baseUniformizer`, with the
  frame's uniformizer in place of `LocalField.uniformizer F`.

## The roots `ϖ_e`

- `TameFrame.aeval_root`: `ϖ_e` is a root of `X ^ e - ϖ` (from `B.root_pow`).
- `TameFrame.minpoly_root`: `minpoly U ϖ_e = X ^ e - ϖ`, the monic irreducible
  polynomial it annihilates.
- `TameFrame.finrank_adjoin_root`: `[U(ϖ_e) : U] = e`.
- `TameFrame.tameRoot_ne_zero`: `ϖ_e ≠ 0`.
- `TameFrame.root_mem_tameField`: `ϖ_e ∈ B.tameField`.
