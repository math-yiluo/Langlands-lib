# The Jacobian of the conjugation map

The module `Langlands.Geometry.Manifold.LinearLieGroup.ConjugationJacobian` computes the
left-trivialized Jacobian of the chart `(X, Y) ↦ e^X u₀ e^Y e^{-X}` of a linear Lie group
near a point `u₀` of an abelian subgroup. It also proves an inverse function theorem for
maps into the group. Here `G ⊆ 𝔸ˣ` is a subgroup with exponential Lie algebra
`h : IsExpLieAlgebra G 𝔤` (`𝔸` a finite-dimensional real Banach algebra). `leftJacobian b Ψ v`
is the matrix, in the coordinates of the basis `b` of `𝔤`, of the left-trivialized derivative
`w ↦ Ψ(v)⁻¹ DΨ(v) w`, as in `Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback`.

## Linear algebra

`det_sliceMap`: let `W` be a subspace of a finite-dimensional real space `V`, `p` a projection
onto `W` (`p v ∈ W`, and `p w = w` for `w ∈ W`), `a` a linear map vanishing on `W`, and `S` a
linear map preserving `W`. Then
`det (S ∘ a + p) = det (S on V / W) · det (a + p)`. Both maps are the identity on `W`, and on
`V / W` they induce `S̄ ∘ ā` and `ā`. The proof compares the block-triangular determinants
(`LinearMap.det_eq_det_mul_det` for an invariant subspace).

## Left-trivialized derivatives

For `Φ : E → 𝔸ˣ`, `leftDeriv Φ v` is the continuous linear map
`w ↦ Φ(v)⁻¹ · DΦ(v) w`, the derivative taken in `𝔸`. The module proves:

- the product rule `leftDeriv_mul`: `L_{ΦΨ}(v) = Ψ(v)⁻¹ L_Φ(v) Ψ(v) + L_Ψ(v)`;
- the rule for the pointwise inverse, `leftDeriv_inv`: `L_{Φ⁻¹}(v) = -Φ(v) L_Φ(v) Φ(v)⁻¹`;
- `leftDeriv_const`: a constant map has zero left derivative;
- `leftDeriv_expUnit_of_commute`: if the values of a continuous linear map `L` commute pairwise,
  the left derivative of `w ↦ exp (L w)` is `L`;
- `leftDeriv_expUnit_comp_zero`: at `0` it is `L` for every `L`;
- `det_leftJacobian_of_eq`: if `leftDeriv Ψ v` is `w ↦ T (b.equivFun.symm w)` for a linear
  `T : 𝔤 → 𝔤`, then `det (leftJacobian b Ψ v) = det T`.

## The charts

Let `p : 𝔤 → 𝔤` be linear. For `v ∈ ℝᵈ` put `Z = b.equivFun.symm v`, `X = sliceX b p v = Z - p Z`
and `Y = sliceY b p v = p Z`. The module defines

- `conjugationChart b p u₀ v = e^X · (u₀ · e^Y) · e^{-X}`, the convention of
  `IsExpLieAlgebra.conjugationSlice`;
- `translationChart b p v = e^Y · e^{-X}`.

Both are smooth as maps into `𝔸` (`contDiff_val_conjugationChart`,
`contDiff_val_translationChart`).

## Inverse function theorem

`exists_openPartialHomeomorph_of_det_ne_zero`: let `Φ : ℝᵈ → G` be `C¹` as a map into `𝔸`,
and let `det (leftJacobian b Φ v₀) ≠ 0`. Then there is an open partial homeomorphism
`e : ℝᵈ → G` with `v₀` in its source that agrees with `Φ` on its source.

Proof: put `g = Φ(v₀)` and `F = b.equivFun ∘ (chart of G at g) ∘ Φ`. The chart is
`x ↦ log (g⁻¹ x)` in coordinates. The derivative of `log` at `1` is the identity, so the derivative
of `F` at `v₀` is `leftJacobian b Φ v₀`, which is invertible. Mathlib's inverse function theorem
(`ContDiffAt.toOpenPartialHomeomorph`) gives a local homeomorphism for `F`. It is restricted to
the open set where `Φ` lands in the chart's source and composed with the inverse chart.

## The Jacobian of the conjugation chart

`det_leftJacobian_conjugationChart`: let `p` be a projection of `𝔤` onto a subspace `W` whose
elements commute pairwise in `𝔸`. Put `u = u₀ e^Y`, and assume `1 - Ad(u⁻¹)` preserves `W`. Then

`det (leftJacobian b (conjugationChart b p u₀) v)
   = det (1 - Ad(u⁻¹) on 𝔤 / W) · det (leftJacobian b (translationChart b p) v)`.

Proof: let `A` be the left derivative of `w ↦ e^{X(w)}` at `v`. Its values lie in `𝔤` by
`IsExpLieAlgebra.inv_mul_fderiv_mem`, and it vanishes on the `W`-directions since `X` does. Put
`a = -A ∘ b.equivFun : 𝔤 → 𝔤`. The left derivative of `w ↦ e^{Y(w)}` is `Y` itself, because `Y`
takes values in the commutative `W` (`leftDeriv_expUnit_of_commute`). The product and inverse
rules give, with `T₀ = Ad(e^X)`:

- translation chart: `L_Θ = T₀ ∘ (a + p)`;
- conjugation chart: `L_Ψ = T₀ ∘ ((1 - Ad(u⁻¹)) ∘ a + p)`.

The two identities are checked in `𝔸` by `noncomm_ring`. Taking determinants and applying
`det_sliceMap` with `S = 1 - Ad(u⁻¹)` gives the formula.

`det_leftJacobian_translationChart_zero`: for an idempotent `p`, the left Jacobian of the
translation chart at `0` is `p - (1 - p)`, an involution, so its determinant is nonzero.

## Origin

This is the coordinate form of the classical computation of the differential of
`(x, u) ↦ x u x⁻¹` in the proof of the Weyl integration formula. At a regular `u`, after
left translation the differential is `Ad(x)` applied to `Ad(u⁻¹) - 1` on the transverse
directions and to the identity on the Cartan directions. The Lean proof computes the
left-trivialized derivatives of the two explicit charts directly.
