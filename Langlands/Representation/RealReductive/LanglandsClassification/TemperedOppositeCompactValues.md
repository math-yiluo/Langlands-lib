# Compact values of the opposite intertwiner

Let `x` be a Harish-Chandra vector of the normalized induction from open-chamber Langlands
data, with smooth representatives `F_a` as in `TemperedOppositeRepresenting`, and let
`r : orbitSpan x → σ.Space` take values in `leviHC` (the `K ∩ M`-finite Harish-Chandra
space of `σ`).

## Contents

- `orbitAct x k`: the action of `k ∈ K` on the finite-dimensional space `orbitSpan x`;
  `orbitVec x k = k⁻¹ · x` and its coordinates `orbitCoeff x i k` in the basis
  `b = Module.finBasis ℂ (orbitSpan x)` depend continuously on `k`
  (`continuous_orbitCoeff`, from continuity of the `K`-action on the finite-dimensional
  space, `continuous_action_maximalCompact`).
- `compactValue r k = ∑ᵢ orbitCoeff x i k • r(bᵢ)`; it is continuous in `k`
  (`continuous_compactValue`) and lies in `leviHC` (`compactValue_mem`).
- `defect_eq_sum`: with `f = compactValue r`,
  `∫ ⟪w, F_x(k n̄)⟫ dn̄ - ⟪w, f(k)⟫ = ∑ᵢ cᵢ(k) (∫ ⟪w, F_{bᵢ}(n̄)⟫ dn̄ - ⟪w, r(bᵢ)⟫)`, because
  `F_x(k n̄) = F_{k⁻¹x}(n̄)` (`K`-equivariance of the representatives) and the scalar
  integral is linear in the vector.
- `inner_compactValue`: if each `r(a)` represents the scalar integrals of `F_a` on `leviHC`,
  then `⟪w, f(k)⟫ = ∫ ⟪w, F_x(k n̄)⟫ dn̄` for every `w ∈ leviHC` and `k ∈ K`.
- `eq_of_inner_leviHC`: two vectors of `leviHC` with the same inner products against
  `leviHC` are equal.
- `compactValue_mul`: `f(k c) = σ(c)⁻¹ f(k)` for `c ∈ K ∩ M`. Both sides lie in `leviHC`; for
  `w ∈ leviHC`, `⟪w, f(k c)⟫ = ∫ ⟪w, F_x(k c n̄)⟫ dn̄ = ∫ ⟪σ(c) w, F_x(k n̄)⟫ dn̄`
  (`integral_inner_mul_zeroLevi`) `= ⟪σ(c) w, f(k)⟫ = ⟪w, σ(c)⁻¹ f(k)⟫` (unitarity).

This is the scalar form of Wallach, *Real Reductive Groups I* (1988), Lemma 5.3.2 and the
first part of §5.3.3, printed p. 145: the restriction to `K` of the intertwining integral
is a continuous `K ∩ M`-covariant function with values in a finite-dimensional space of
`K ∩ M`-finite vectors.
