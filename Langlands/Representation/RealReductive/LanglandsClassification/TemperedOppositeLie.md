# Equivariance of the opposite intertwiner

The map `x ↦ oppositeVector x` restricts to a linear map `oppositeMap` between the
Harish-Chandra modules of the normalized inductions from `P` and from `P.opposite`. This
module proves that it intertwines the actions of `K` and of the complexified Lie algebra.

## Contents

- `exp_zero_smul`: `exp (0 • X) = 1`, from the one-parameter law `exp_add_smul`.
- `hasDerivAt_exp_inv_mul`: if `s ↦ Φ(exp(s X)⁻¹ h)` has derivative `Φ₁(h)` at `0` for every
  `h`, then at every `t` it has derivative `Φ₁(exp(t X)⁻¹ h)`; this uses
  `exp((t + s) X) = exp(t X) exp(s X)`.
- `eq_of_forall_inner_leviHC`: vectors of `σ.Space` with the same inner products against
  `leviHC` are equal, since `leviHC` is dense (`dense_harishChandraSpace`).
- `hasDerivAt_integral_exp`: the derivative at `0` of
  `t ↦ ∫ ⟪z, F_x(exp(t X)⁻¹ g n̄)⟫ dn̄` is `∫ ⟪z, F_{dπ(X) x}(g n̄)⟫ dn̄`, for `z`
  `K ∩ M`-finite. Differentiation under the integral sign
  (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`) applies with the dominating
  function of `exists_integrable_bound` for the vector `dπ(X) x` and the compact set
  `{exp(t X)⁻¹ g : t ∈ [-1, 1]}`; the pointwise derivatives come from
  `hasDerivAt_exp_inv_mul` and the derivative property of the smooth representatives.
- `oppositeMap`: `x ↦ oppositeVector x` as a linear map into the Harish-Chandra space of the
  opposite induction (`oppositeVector_mem_harishChandraSpace`); `oppositeMap_kAction`:
  `K`-equivariance.
- `represent_oppositeMap_apply`, `inner_represent_oppositeMap`: for smooth representatives
  `F'` of the opposite induction (`represent'`), `F'_{oppositeMap x}` restricts to `f_x` on
  `K`, so `⟪z, F'_{oppositeMap x}(g)⟫ = ∫ ⟪z, F_x(g n̄)⟫ dn̄` for all `g` and `K ∩ M`-finite
  `z` (`inner_eq_integral`).
- `oppositeMap_lieOperator`: `oppositeMap (dπ(X) x) = dπ'(X) (oppositeMap x)` for `X` in
  the real Lie algebra.
- `oppositeMap_lieAction`: the same for the complexified Lie algebra.

## Proof of `oppositeMap_lieOperator`

Fix `g ∈ G` and `w ∈ leviHC`. The function `t ↦ ⟪w, F'_{j x}(exp(t X)⁻¹ g)⟫` equals
`t ↦ ∫ ⟪w, F_x(exp(t X)⁻¹ g n̄)⟫ dn̄` by `inner_represent_oppositeMap`. Its derivative at
`0` is `⟪w, F'_{dπ'(X) j x}(g)⟫` by the derivative property of `represent'`, and
`∫ ⟪w, F_{dπ(X) x}(g n̄)⟫ dn̄ = ⟪w, F'_{j(dπ(X) x)}(g)⟫` by `hasDerivAt_integral_exp` and
`inner_represent_oppositeMap`. Uniqueness of derivatives and
`eq_of_forall_inner_leviHC` give `F'_{j(dπ(X) x)} = F'_{dπ'(X) j x}`, and applying the
embedding of smooth vectors (which inverts `represent'`) gives the claim. For a complex
element `Z = ∑ cᵢ ⊗ Xᵢ` both sides are additive in `Z` and `harishChandraLieAction_tmul`
reduces to the real case.

This is the Lie algebra part of Wallach, *Real Reductive Groups I* (1988), §5.3.3, printed
p. 146 (the intertwining integral commutes with left translation, hence with the derived
action).
