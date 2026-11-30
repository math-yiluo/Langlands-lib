# The Weyl discriminant of `GL_n` in terms of eigenvalues

Module `Langlands.BaseChange.WeylDiscriminantEigenvalues`, namespace `Langlands.BaseChange`.

The discriminant `weylDiscriminant γ` of `Langlands.BaseChange.WeylIntegrationData` is the
coefficient of `Xⁿ` in the characteristic polynomial of `linearAdjoint γ - 1`, where
`linearAdjoint γ` is the map `X ↦ γ X γ⁻¹` on `n × n` matrices. This module proves that it
is a conjugation invariant, that it commutes with field homomorphisms, and that it equals
`∏_{i ≠ j} (1 - d_i / d_j)` at a diagonal matrix `diag(d_1, …, d_n)`.

## Results

Throughout, `F` is a field and `n` a natural number.

- `stdBasis_repr_apply`: the coordinates of a matrix `X` in the standard basis
  `Matrix.stdBasis F (Fin n) (Fin n)` of matrix units are its entries: the coordinate at
  `(i, j)` is `X i j`.
- `toMatrix_linearAdjoint_sub_one_apply`: in this basis, the matrix of
  `linearAdjoint γ - 1` has entry `γ_{p.1 q.1} (γ⁻¹)_{q.2 p.2} - [p = q]` at the pair of
  index pairs `(p, q)`.
- `weylDiscriminant_conj u γ`: `weylDiscriminant (u * γ * u⁻¹) = weylDiscriminant γ` for
  all `u, γ ∈ GL_n(F)`.
- `map_weylDiscriminant φ γ`: for a ring homomorphism `φ : F →+* E` into a field `E`,
  `φ (weylDiscriminant γ) = weylDiscriminant (GeneralLinearGroup.map φ γ)`.
- `weylDiscriminant_diagonalUnits d`: for `d : Fin n → Fˣ`,
  `weylDiscriminant (Iwasawa.diagonalUnits d) = ∏_{(i, j) ∈ offDiag} (1 - d i / d j)`, the
  product over all ordered pairs `(i, j)` of distinct indices.
- `map_weylDiscriminant_eq_prod_of_conj φ γ h d hd`: if `h ∈ GL_n(E)` and
  `h⁻¹ * GeneralLinearGroup.map φ γ * h = Iwasawa.diagonalUnits d`, then
  `φ (weylDiscriminant γ) = ∏_{(i, j) ∈ offDiag} (1 - d i / d j)`.

## Proofs

`toMatrix_linearAdjoint_sub_one_apply` evaluates `linearAdjoint γ - 1` on the matrix unit
`E_{q.1 q.2}` and reads off the entry at `p` using `stdBasis_repr_apply`: the entry of
`γ E_{q.1 q.2} γ⁻¹` at `(p.1, p.2)` is `γ_{p.1 q.1} (γ⁻¹)_{q.2 p.2}`, and the entry of
`E_{q.1 q.2}` is `1` exactly when `p = q`.

`weylDiscriminant_conj`. Conjugation by `u` on the matrix algebra is a linear equivalence
`e` (with inverse conjugation by `u⁻¹`), and `e ∘ (linearAdjoint γ - 1) ∘ e⁻¹` equals
`linearAdjoint (u γ u⁻¹) - 1`. Characteristic polynomials are invariant under conjugation by
a linear equivalence (`LinearEquiv.charpoly_conj`), so the coefficients agree.

`map_weylDiscriminant`. By `LinearMap.charpoly_toMatrix`, the characteristic polynomial of
`linearAdjoint γ - 1` is that of its matrix in the standard basis. The entry formula
`toMatrix_linearAdjoint_sub_one_apply` shows that the matrix for
`GeneralLinearGroup.map φ γ` over `E` is the entrywise image under `φ` of the matrix for `γ`
over `F`. The characteristic polynomial of the image matrix is the image polynomial
(`Matrix.charpoly_map`), and taking the coefficient of `Xⁿ` commutes with `φ`
(`Polynomial.coeff_map`).

`weylDiscriminant_diagonalUnits`. For `γ = diag(d)` the entry formula shows that the matrix
of `linearAdjoint γ - 1` is diagonal with entry `d i / d j - 1` at the index pair `(i, j)`.
Its characteristic polynomial is `∏_{(i, j)} (X - (d i / d j - 1))`
(`Matrix.charpoly_diagonal`). Splitting the index pairs into the diagonal pairs, which
contribute `Xⁿ`, and the off-diagonal pairs gives
`(∏_{(i, j) ∈ offDiag} (X - (d i / d j - 1))) * Xⁿ`, whose coefficient of `Xⁿ` is the value
of the first factor at `0`, namely `∏_{(i, j) ∈ offDiag} (1 - d i / d j)`.

`map_weylDiscriminant_eq_prod_of_conj` combines the three previous results:
`φ (weylDiscriminant γ) = weylDiscriminant (map φ γ)`, which equals the discriminant of the
conjugate `h⁻¹ (map φ γ) h = diag(d)`.

## Source and provenance

The discriminant is `D_G(γ)` of Henniart–Lemaire, II.2.10, as recorded in
`Langlands.BaseChange.WeylIntegrationData`. The formula
`D_G(γ) = ∏_α (1 - α(γ))` over the roots `α` of a maximal torus containing `γ` is the
standard description of the Weyl discriminant (Harish-Chandra's `D_G`), used for instance in
Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group*, in *Harmonic Analysis on Reductive Groups*, Progr. Math. 101, Birkhäuser (1991), §3,
proof of Proposition 4, printed p. 107. For `GL_n` with `γ` diagonalized as `diag(d)`, the
roots take the values `d i / d j` for `i ≠ j`, which gives `weylDiscriminant_diagonalUnits`.
The proofs here are derived for this formalization from the definition through the
characteristic polynomial.
