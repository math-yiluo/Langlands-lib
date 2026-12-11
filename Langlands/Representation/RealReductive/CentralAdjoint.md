# The adjoint action of central elements

For a real reductive group `R : RealReductiveGroup 𝔸 G`, the adjoint action `R.adjoint`
of `g ∈ G` on the Lie algebra `𝔤 = R.lieAlgebra` is conjugation by the unit
`R.toUnits g` in the ambient algebra `𝔸`. The module proves the standard fact that a
central element `z` of `G` acts trivially on `𝔤`. Translation by `z` therefore changes
neither the Weyl discriminant nor regularity.

## Declarations

- `RealReductiveGroup.adjoint_eq_one_of_mem_center`: `Ad(z) = 1` for `z` in the centre of
  `G`. Let `u = R.toUnits z` and `X ∈ 𝔤`. The curve `f(t) = R.toUnits (R.exp (t • X))` has
  derivative `X` at `0` (`hasDerivAt_toUnits_exp_smul`). Since `z` commutes with every
  `R.exp (t • X)`, the curve `t ↦ u f(t) u⁻¹` equals `f`. Its derivative at `0` is
  `u X u⁻¹`, and uniqueness of derivatives gives `u X u⁻¹ = X`.
- `RealReductiveGroup.adjoint_mul_of_mem_center`: `Ad(z g) = Ad(g)` for central `z`.
- `RealReductiveGroup.weylDiscriminant_mul_of_mem_center`: the Weyl discriminant of
  `z g` equals that of `g`. It is a coefficient of the shifted characteristic polynomial
  `det((t + 1) I - Ad(z g))` (`weylDiscriminantCoefficients`), and `Ad(z g) = Ad(g)`.
- `RealReductiveGroup.isRegular_mul_iff_of_mem_center`: `z g` is regular (`IsRegular`)
  exactly when `g` is.
