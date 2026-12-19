# The adjoint determinant line is a weight line

Let `G` be an affine group scheme over a field `F`, `χ` a cocharacter of `G`
whose dynamic subgroups `parabolic χ` and `unipotent χ` are represented by
`iP : P ⟶ G` and `iU : U ⟶ G`, and fix finite coordinates `cG` of `Lie G`
(rank `N`) and `cU` of `Lie U` (rank `d`). The vector
`adjointExteriorCoordinates cG cU iU F` is the top exterior power of
`Lie U ⊆ Lie G` written in the standard basis of `⋀^d F^N`, and
`adjointExteriorRepresentation cG` is `⋀^d Ad` (`AdjointDeterminantLine`).

## Declarations

- `coeff_weightMatrix_mulVec`: for a cocharacter `ψ` of `GL_n` over a field
  and a constant vector `v`, the `T^a`-coefficient of `ψ(T) v` is
  `E_a v`, where `E_a = weightProjector ψ a`.
- `exists_weightProjector_mulVec_adjointExteriorCoordinates`: for every
  cocharacter `ν : 𝔾_m → P`, the determinant vector `e` of `Lie U` lies in a
  single weight space of `⋀^d Ad ∘ iP ∘ ν`: there is `w ∈ ℤ` with
  `E_a e = e` for `a = w` and `E_a e = 0` otherwise.

## Proof

`P` acts on the line spanned by `e` through the adjoint determinant character
`δ_P = adjointDeterminantCharacter hP hU cU`
(`adjointExteriorCoordinates_character_action`). The character `ν ≫ δ_P` of
`𝔾_m` is `t ↦ t^w` for some `w ∈ ℤ` (`Gm.exists_eq_multiplication`). Evaluating
the character action at the universal point `T` of `𝔾_m`, over the Laurent
polynomial ring `F[T, T⁻¹]`, gives `ψ(T) e = T^w e` for
`ψ = ν ≫ iP ≫ ⋀^d Ad`, using that the coordinates `e` are compatible with the
base change `F → F[T, T⁻¹]` (`adjointExteriorCoordinates_naturality`). Comparing
`T^a`-coefficients with `coeff_weightMatrix_mulVec` gives the claim.
