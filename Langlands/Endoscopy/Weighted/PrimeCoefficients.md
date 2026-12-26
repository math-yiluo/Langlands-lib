# The coefficients of the inversion formula on a chamber and on a wall

The module `Langlands.Endoscopy.Weighted.PrimeCoefficients` computes the coefficients
`θ_P θ_P^Q⁻¹` of Arthur's inversion formula as polynomials. For the face with vanishing simple
roots `K ⊆ Δ_P`, `chamberCoeff P K Λ` is `vol(K) vol(Δ_P)⁻¹ ∏_{α ∈ Δ_P \ K} iΛ(α)`.

- `thetaOf_mul_inv_thetaOf` gives the quotient of `θ` for nested subfamilies.
- `theta_mul_inv_theta_inter`: on a chamber, `θ_P θ_P^Q⁻¹ = chamberCoeff P (faceIndices a P Q)`
  wherever no simple root vanishes.
- Let `Q₁` be the wall face of a simple root `γ`, i.e. `faceIndices a P Q₁ = {γ}`. Then:
  - `coe_restrictedRoot_wall`: projection to `faceSpace R a Q₁` subtracts the component along
    `γ`.
  - `gramVolume_wall`: `vol(S) = ‖γ‖ vol(S \ γ projected to the wall)` for `γ ∈ S`. This follows
    from `gramVolume_sumElim_sub_starProjection`.
  - `theta_wall_mul_inv`: the coefficients of the inversion formula for the chamber `Q₁` of its
    own space are the coefficients `chamberCoeff P` of the chamber `P`, evaluated at the
    parameter extended from the wall.
