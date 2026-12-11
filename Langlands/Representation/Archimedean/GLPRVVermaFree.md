# Lower Verma modules of `𝔤𝔩_n(ℂ)` are free over `U(𝔫⁺)`

`Langlands/Representation/Archimedean/GLPRVVermaFree.lean` concerns the lower Verma module
`M⁻(λ) = U / (U 𝔫⁻ + Σ_p U (E_pp - λ_p))` of the module `LowerVerma`, where
`U = U(𝔤𝔩_n(ℂ))`. It proves that `y ↦ y · gen` is injective on the image of `U(𝔫⁺)` in `U`
(`incUp_eq_zero_of_smul_gen`).

## Proof

The proof uses the Poincaré–Birkhoff–Witt basis `basisU` of `U` from the module `LowerVermaPBW`.
Each basis vector `E^α` factors as an ordered monomial of `U(𝔫⁺)` times an ordered monomial of
`U(𝔟⁻)`, where `𝔟⁻` is the lower triangular Borel subalgebra. Let `χ` be the character of
`U(𝔟⁻)` that kills `𝔫⁻` and sends `E_pp` to `λ_p`.

The linear map `piProj : U → U` is defined on the basis by
`E^β_up · E^γ_lo ↦ χ(E^γ_lo) E^β_up`. It has the following properties:
- `piProj (u z) = χ(z) piProj(u)` for `z ∈ U(𝔟⁻)` (`piProj_mul_incLo`);
- it vanishes on the left ideal defining `M⁻(λ)` (`piProj_eq_zero_of_mem`);
- it is the identity on the image of `U(𝔫⁺)` (`piProj_incUp`).

Hence, if `y · gen = 0`, that is `y` lies in the ideal, then `y = piProj(y) = 0`.

## Source

This is the freeness of Verma modules over the opposite nilradical, here over `U(𝔫⁺)` because
upper and lower triangular subalgebras are exchanged; compare J. E. Humphreys, *Introduction to
Lie Algebras and Representation Theory*, Graduate Texts in Mathematics 9, Springer, §20.3
(p. 110), where `Z(λ)` is shown to be isomorphic to `U(N⁻)` as a `U(N⁻)`-module.
