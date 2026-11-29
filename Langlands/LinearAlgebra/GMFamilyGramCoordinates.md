# Gram volumes and Lebesgue measure in linear coordinates

Module `Langlands.LinearAlgebra.GMFamilyGramCoordinates`. The main term of the inner product of
truncated Eisenstein series in Lapid's formula (2) (2011, §3, p. 313) contains the covolume
`vol(𝔞_Q^G/L_Q)`. The Library states it with measures fixed by chosen coordinates of the spaces
`𝔞_P^*`, while Lapid's Lemma 8 (§7, pp. 326–327) integrates over the Euclidean space `𝔞_M^G` with
its own volume. This module contains the linear algebra and measure theory used to compare the
two normalizations. Throughout, `V` is a real inner product space and `gramVolume v`
(from `Langlands.LinearAlgebra.GMFamilies`) is the square root of the Gram determinant of a
finite family `v`, that is, the volume of the parallelepiped it spans.

## Results

- `gram_transform`, `gramVolume_transform`: for a square matrix `N` the family
  `w_j = ∑_i N_{ij} v_i` has Gram matrix `Nᵀ G(v) N`, hence `gram(w) = |det N| · gram(v)`.
- `gramVolume_eq_sqrt_det`, `gramVolume_eq_abs_det_toMatrix'`: the Library's formulas for
  `gramVolume` (square root of the Gram determinant; absolute determinant of the coordinate
  matrix in an orthonormal basis), stated for an arbitrary decidable equality on the index type.
- `gramVolume_sumElim_sub_starProjection`: if `u` is a basis of a subspace `U` (linearly
  independent, `|ι| = dim U`), then `gram(u, w) = gram(u) · gram(w − pr_U w)`. Proof: subtracting
  `pr_U w_j = ∑_i X_{ij} u_i` is a unipotent change of family (`gramVolume_transform` with a block
  matrix of determinant `1`); afterwards the Gram matrix is block diagonal.
- `gramVolume_mul_gramVolume_of_inner_eq`: two families `z`, `c` of a subspace `Z` with
  `|κ| = dim Z` and `⟪z_r, c_s⟫ = δ_{rs}` satisfy `gram(z) · gram(c) = 1`. Proof: in an
  orthonormal basis of `Z` the coordinate matrices satisfy `Zᵀ C = 1`.
- `volume_parallelepiped_inner`: for `p : Fin n → V` and `w : κ → V` with `|κ| = n = dim V`, the
  parallelepiped in `ℝⁿ` spanned by the coordinate vectors `(⟪p_k, w_j⟫)_k` has Lebesgue measure
  `gram(p) · gram(w)`. Proof: its matrix is `Pᵀ W` for the coordinate matrices `P`, `W` of `p`, `w`
  in an orthonormal basis.
- `map_volume_linearEquiv`: for a linear isomorphism `Φ : ℝ^ι ≃ V` (with `V` finite-dimensional
  and Borel), `Φ_*(dX) = gram(Φ e_i)⁻¹ · dV`. Proof: `Φ_*(dX)` is the Haar measure of the basis
  `Φ e_i`, and the Euclidean volume gives the parallelepiped of that basis the measure
  `gram(Φ e_i)` (uniqueness of Haar measure).
- `integral_add_linearEquiv`: consequently `∫ g(y₀ + Φ X) dX = gram(Φ e_i)⁻¹ ∫_V g`.
- `exists_eq_smul_volume_of_measurePreserving`: if a linear isomorphism
  `A : ℝ^α × ℝ^β ≃ ℝ^γ` carries `ν × dz` to Lebesgue measure, then `ν = c · dX` for some `c > 0`.
  Proof: `ν × dz` is the image of Lebesgue measure under `A⁻¹`, a Haar measure, hence a positive
  multiple `c` of Lebesgue measure on the product; evaluating on `s × [0,1]^β` gives `ν(s) = c dX(s)`.

## Source

The identities are standard linear algebra (Gram determinants, the Schur complement of a block
Gram matrix, uniqueness of Haar measure). They serve the argument of E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, in *On Certain L-Functions*,
Clay Math. Proc. 13 (2011), §8,
p.328, where the integrated main term is rewritten in the Euclidean normalization of Lemma 8.
