# The cocentre image of a norm is a norm

Let `D` be an unramified similitude datum over a characteristic-zero nonarchimedean local field
`F`, with cyclic algebra `L`, generator acting on the upper coefficient algebra by
`D.coefficientAction` and on the upper matrix algebra by `D.matrixAction`, cyclic action
`θ = D.action` on the upper similitude group, and norm `N(δ) = δ θ(δ) ⋯ θ^{d-1}(δ)`. The
cocentre projection of a similitude is the pair formed by its determinant over the coefficient
algebra and its multiplier (`cocentreProjection`). This module proves one direction of the
elliptic norm criterion of Labesse, Astérisque 257 (1999), Proposition 2.5.3, p. 61: the
cocentre image of a norm is a norm.

## Determinants

- `determinant_val`: the determinant of a similitude is the determinant of its matrix in
  coefficient coordinates (`matrixCoordinates`).
- `det_matrixExtend`: the determinant commutes with base change of matrices, since the base
  change applies the ring homomorphism `coefficientExtend` entrywise (`RingHom.map_det`).
- `det_matrixAction`: likewise the determinant of `θ` applied to a matrix is the coefficient
  action applied to the determinant.
- `det_conj`: the determinant is invariant under conjugation by an ambient unit.
- `determinant_action`, `determinant_norm`: the determinant of `θ(g)` is the coefficient action
  on the determinant of `g`, and hence (`orderedNorm_hom`) the determinant of `N(δ)` is the
  cyclic norm of the determinant of `δ`.

## The two statements

- `isCocentreNorm_of_isNormOf`: if `D.IsNormOf γ δ`, the cocentre image of `γ` is the cyclic
  norm of the cocentre image of `δ` (`IsCocentreNorm`). The multiplier part is the multiplier
  clause of `IsNormOf`. For the determinant, the base change of the determinant of `γ` is the
  determinant of the base change of `γ`, which is unchanged by the ambient conjugation of
  `IsNormOf` into `N(δ)`, and the determinant of `N(δ)` is the cyclic norm of that of `δ`.
- `isNormOf_of_norm_eq`: an upper similitude `b` with `N(b)` equal to the base change of `γ`
  is a norm-preimage of `γ`. The conjugating unit is `1`, and the multipliers match because
  the multiplier of `N(b)` is the embedded norm of the multiplier of `b` (`norm_multiplier`)
  and `algebraMap F L` is injective.
