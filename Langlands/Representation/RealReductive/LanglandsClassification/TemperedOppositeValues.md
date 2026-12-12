# The compact values of the opposite intertwiner

For a Harish-Chandra vector `x` of the normalized induction from open-chamber Langlands
data, this module fixes canonical compact values `oppositeValue x : K → σ.Space`
(the function `f_x`) and proves the scalar opposite intertwining formula for any smooth
vector of the opposite induction that restricts to `f_x` on `K`.

## Contents

- `representingVector a`: a vector of `leviHC` representing `w ↦ ∫ ⟪w, F_a(n̄)⟫ dn̄` on
  `leviHC` (it exists by `exists_representing`; the definition chooses one, and returns `0`
  if none exists). `oppositeValue x = compactValue (oppositeRep x)` with these vectors.
- `continuous_oppositeValue`, `oppositeValue_mem` (values in `leviHC`),
  `inner_oppositeValue`: `⟪w, f_x(k)⟫ = ∫ ⟪w, F_x(k n̄)⟫ dn̄` for `w ∈ leviHC`.
- `inner_action_oppositeValue`: the same for `w = σ(m) z`, `m ∈ M`, `z` `K ∩ M`-finite
  (`scalarIntegral_action_eq`).
- `eq_oppositeValue`: a vector of `leviHC` with the inner products of `f_x(k)` equals
  `f_x(k)`; it gives `oppositeValue_add`, `oppositeValue_smul` (linearity in `x`) and
  `oppositeValue_kAction`: `f_{k₀ · x}(k) = f_x(k₀⁻¹ k)`.
- `oppositeValue_mul`: `f_x(k c) = σ(c)⁻¹ f_x(k)` for `c ∈ K ∩ M`.
- `inner_eq_integral`: if `F'` is a smooth vector of the induction from `P.opposite` with
  `F'(k) = f_x(k)` for `k ∈ K`, then for every `g ∈ G` and `K ∩ M`-finite `z`,
  `⟪z, F'(g)⟫ = ∫ ⟪z, F_x(g n̄)⟫ dn̄`.

## Proof of `inner_eq_integral`

Write `g = k s n̄₀` with `k ∈ K`, `s ∈ MA` and `n̄₀ ∈ N̄` (`exists_compact_levi_opposite`).
Covariance of `F'` for the opposite pair gives
`⟪z, F'(k s n̄₀)⟫ = e^{-(ν-ρ)(H)} ⟪σ(m_s) z, f_x(k)⟫`, and `inner_action_oppositeValue`
turns this into `e^{-(ν-ρ)(H)} ∫ ⟪σ(m_s) z, F_x(k n̄)⟫ dn̄`. By
`OppositeRadicalConjugationStatement`, conjugation by `s` maps the Haar measure to
`e^{-2ρ(H)}` times itself, and `integral_inner_apply_mul_levi_mul` identifies the last
expression with `∫ ⟪z, F_x(k s n̄₀ n̄)⟫ dn̄`. This is Wallach, *Real Reductive Groups I*
(1988), §5.3.3, printed p. 146.
