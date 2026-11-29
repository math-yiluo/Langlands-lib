# Slices of fixed central parameter

Module `Langlands.LinearAlgebra.GMFamilyCentralSlice`. In the proof of Proposition 2 (Lapid
2011, §8, p.328) the main terms are integrated over pairs `(λ, λ')` of spectral parameters with
the same central component. For fixed `λ` the parameter `λ'` runs over an affine slice, and a
linear change of variables carries this slice onto the space `𝔞_M^G` on which Lemma 8 integrates.
This module contains the linear algebra and measure theory of that change of variables, in a
finite-dimensional real inner product space `V` with the Gram volume `gramVolume` of
`Langlands.LinearAlgebra.GMFamilies`.

## Results

- `gramVolume_sumElim_of_orthogonal`: if every `u_i` is orthogonal to every `w_j`, then
  `gram(u, w) = gram(u) · gram(w)` (the Gram matrix is block diagonal).
- `gramVolume_neg`: `gram(−v) = gram(v)`.
- `integral_sub_linearMap`: let `L : ℝʳ → U` be an injective linear map onto a subspace `U` of
  dimension `r`, let `y₀ ∈ U`, `c ≥ 0` and `g : U → ℂ`. Then
  `∫ g(y₀ − L u) d(c · du) = c · gram(L e_i)⁻¹ ∫_U g`.
  Proof: `L` is bijective by dimension count; `integral_add_linearEquiv` of
  `Langlands.LinearAlgebra.GMFamilyGramCoordinates` applied to the isomorphism `−L`, together with
  `gramVolume_neg`.
- `gramVolume_mul_eq_of_map` (the constant of a central slice): let `U ≤ a` be subspaces of `V`
  with `dim U = r`, let `Ψ : ℝⁿ ≃ a` and `N : ℝʳ × ℝᵐ ≃ ℝⁿ` be linear isomorphisms, and let
  `ν = c · du` with `c > 0`. Assume that `N` carries `ν × dz` to `δ · dx` with `δ > 0`, that
  `Ψ N(u, 0) ∈ U` for all `u`, and that the vectors `Ψ N(0, e_k)` are in duality with a family
  `z_1, …, z_m` of `Uᗮ ⊓ a`, i.e. `⟪Ψ N(0, e_k), z_s⟫ = δ_{ks}`. Then
  `c · gram(Ψ e_k) · gram(z) = δ · gram(Ψ N(e_i, 0))`.

## Proof of `gramVolume_mul_eq_of_map`

Let `M : ℝ^{r ⊕ m} ≃ a` be `Ψ ∘ N` composed with the identification
`ℝ^{r ⊕ m} ≃ ℝʳ × ℝᵐ`, which preserves Lebesgue measure (`measurePreserving_sumPiEquivProdPi`).
Pushing Lebesgue measure forward along the two factorizations of `M` and using
`map_volume_linearEquiv` for `M` and for `Ψ` gives
`gram(M e)⁻¹ · da = c⁻¹ δ gram(Ψ e)⁻¹ · da`; evaluating on the unit ball yields
`gram(M e)⁻¹ = c⁻¹ δ gram(Ψ e)⁻¹`.

The family `M e` consists of `u_i = Ψ N(e_i, 0)`, a basis of `U` (since `dim U = r`), followed by
`K_k = Ψ N(0, e_k)`. By `gramVolume_sumElim_sub_starProjection`,
`gram(M e) = gram(u) · gram(w)` with `w_k = K_k − pr_U K_k ∈ Uᗮ ⊓ a`. The vectors `z_s` are
orthogonal to `U`, so `⟪w_k, z_s⟫ = ⟪K_k, z_s⟫ = δ_{ks}`; since `dim(Uᗮ ⊓ a) = n − r = m`,
`gramVolume_mul_gramVolume_of_inner_eq` gives `gram(w) · gram(z) = 1`. Substituting
`gram(w) = gram(z)⁻¹` into the first identity and clearing the (nonzero) denominators gives the
claim.

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in *On
Certain L-Functions*, Clay Math. Proc. 13 (2011), §8, p.328, rewrites the integral over `λ'` at fixed
central parameter as an integral over `𝔞_M^G` with the measure of Lemma 8. The
change-of-variables identities follow from Gram determinants and Haar measure in linear coordinates.
