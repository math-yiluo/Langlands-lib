# Surjective affine-linear maps of affine spaces are flat

Module: `Langlands.AlgebraicGeometry.AffineLinearFlat`.

## Mathematical origin

In the proof of Proposition 5.7.2 of Ngô, *Le lemme fondamental pour les algèbres de Lie*
(Publ. Math. IHÉS 111 (2010); printed p. 103), the surjectivity of the linear map from the
space of sections `𝒜` to the finite-dimensional space of truncated local values
`∏_i 𝔠(Ō_{x_i} / ε^{N_i} Ō_{x_i})` is used to bound codimensions: the strata are pulled back
along this map. Pullback preserves codimension because a surjective linear map of affine
spaces is flat, indeed a trivial fibration after a linear change of coordinates. This module
states that flatness for affine-linear maps given in coordinates. It is a derived statement
supporting Ngô's argument, not a statement printed in the source.

## `comorphism`

For a field `K`, a finite type `ι` with decidable equality, a type `κ`, a `K`-linear map
`A : (ι → K) →ₗ[K] (κ → K)` and `c : κ → K`, `comorphism K A c` is the `K`-algebra map
`MvPolynomial κ K →ₐ[K] MvPolynomial ι K` (defined by `MvPolynomial.aeval`) sending the
variable `y_j` to

`C (c j) + Σ_i C (A (Pi.single i 1) j) * X i`,

the affine-linear form whose linear part is the `j`-th row of the matrix of `A` in the
standard bases. On `K`-points, `Spec.map` of this map sends `v ∈ K^ι` to `A v + c ∈ K^κ`.

## `FlatStatement`

For all `K`, `ι`, `κ` as above, every surjective `A` and every `c`, the morphism of schemes

`Spec.map (CommRingCat.ofHom (comorphism K A c).toRingHom) :
  Spec (MvPolynomial ι K) ⟶ Spec (MvPolynomial κ K)`

is flat (`AlgebraicGeometry.Flat`).

## Mathematical justification

Surjectivity of `A` means the rows `ℓ_j` of `A` are linearly independent linear forms on
`K^ι`; in particular `κ` is finite. Complete them to a basis `(ℓ_j)_{j ∈ κ} ∪ (m_s)_{s ∈ σ}` of
the dual of `K^ι`. The `K`-algebra map
`MvPolynomial (κ ⊕ σ) K ⟶ MvPolynomial ι K`, `y_j ↦ c j + ℓ_j`, `z_s ↦ m_s`, is an
isomorphism (an invertible affine change of coordinates), and under it `comorphism K A c` is
the inclusion of `MvPolynomial κ K` into
`MvPolynomial (κ ⊕ σ) K ≅ MvPolynomial σ (MvPolynomial κ K)`, a free, hence flat, extension.

## Scope

This file defines `comorphism`, states `FlatStatement` and does not prove it.
