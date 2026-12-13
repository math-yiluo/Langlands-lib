# Local Jacquet integrals at a complex place of the rank-two example

`Langlands.Covering.KazhdanPatterson.KPRankTwoComplexPlaceJacquet` computes the archimedean
local factor of the rank-two Whittaker product expansion of §II.3 of Kazhdan and Patterson,
*Metaplectic forms* (Publ. Math. IHÉS 59, 1984; the rank-two computation is on pp. 130–131).
At a complex place `w` of a totally complex number field `K`, the cover splits over `GL₂(K_w)`
(§0.1 of the source), and a genuine function on the cover is determined by a function `F` on
`GL₂(ℂ)`. The local Jacquet integral `kpRankTwoWhittakerLocalJacquetIntegral`

`J(u, ψ, μ, f₀, η, w₀, h) = ∫ ψ(-x) f₀(η w₀ u(x) h) dμ(x)`

of the genuine extension of `F` is then the coordinate Jacquet integral
`kpComplexCoordinateJacquetIntegral F` of §I.6 of the source (in the form used by Corollary
II.2.4), up to explicit torus characters and a measure-scaling constant.

## General statements

- `kpRankTwoWhittakerLocalJacquetIntegral_left_mul`: if `f₀(η g) = c f₀(g)` for all `g`, the
  Jacquet integral at `η` is `c` times the integral at `1`.
- `kpRankTwoWhittakerLocalJacquetIntegral_left_mul_scale`: this together with
  `kpRankTwoWhittakerLocalJacquetIntegral_scale` (module `KPRankTwoWhittakerCharacterScaling`):
  if moreover `m u(x) m⁻¹ = u(a x)`, `f₀(w₀ m⁻¹ w₀⁻¹ g) = c f₀(g)` and `μ.map (a ·) = cμ • μ`,
  then the integral for the character `x ↦ ψ(a x)` at `η` and `m⁻¹ h` is `c' · c · cμ` times the
  integral for `ψ` at `1` and `h`.
- `exists_map_mulLeft_eq_smul`: on a second countable locally compact topological field,
  multiplication by `a ≠ 0` maps an additive Haar measure `μ` to `cμ • μ` with `cμ` finite and
  nonzero. The image measure is again an additive Haar measure (multiplication by `a` is an
  additive homeomorphism), so it is the multiple of `μ` by the Haar scalar factor
  `Measure.addHaarScalarFactor`, a positive real number (Mathlib's uniqueness of Haar measure).

## Genuine extensions through a splitting

Let `c` be a central two-cocycle on `G` with values in `A`, `L : G ≃* G'`, and `j : G' →* E` a
homomorphism into the extension `E` of `G` by `A` with `L(p(j y)) = y` for all `y`, where `p` is the
projection. Let `ε : A →* ℂˣ`.

- `kpGenuineExtension c j L ε F`: the function `g ↦ ε(a) F(L(p g))` on `E`, where
  `a ∈ A` is the central part of `g · j(L(p g))⁻¹`.
- `projection_splitting_symm`: `p(j(L x)) = x`.
- `eq_inl_mul_splitting`, `exists_eq_inl_mul_splitting`: every `g ∈ E` is `inl(a) j(y)`, with
  `y = L(p g)` and `a` as above.
- `kpGenuineExtension_inl_mul_splitting`: the value at `inl(a) j(y)` is `ε(a) F(y)`;
  `kpGenuineExtension_splitting`: the value at `j(y)` is `F(y)`.
- `kpGenuineExtension_inl_mul`: left translation by `inl(b)` multiplies by `ε(b)`.
- `kpGenuineExtension_mul_splitting`, `kpGenuineExtension_splitting_mul`: right and left
  translation by `j(x)` correspond to right and left translation of `F` by `x` (for the left
  translation, `inl(a)` is central).
- `kpGenuineExtension_const_mul`: the extension is linear in `F` for scalar multiples.
- `kpGenuineExtension_inl_mul_splitting_diagonal_mul`: for `F` in the principal series
  `Langlands.Archimedean.principalSeries ℂ r χ` of `GL_r(ℂ)`, left translation by
  `inl(ζ) j(diag(d))` multiplies the extension by
  `ε(ζ) · principalSeriesCharacter ℂ r χ d`.
- `central_mul_conj_eq_conj`: in a group, conjugation by `z y` with `z` central is conjugation
  by `y`.
- `val_eq_default_val_of_unique`: an element of a subtype carrying a `Unique` structure is its
  default element.

## The complex place

Here `K` is totally complex, `D` is cocycle data of the rank-`r` (from the fourth item on, rank-two)
example with values in `A`, `A` is killed by `n`, and `j` is a family of splittings at the complex
places in the sense of `IsKPComplexPlaceSplitting`, transported along
`kpComplexPlaceLinearEquiv : GL_r(K_w) ≃* GL_r(ℂ)`.

- `kpComplexPlaceSplitting_upperUnipotent`: on the upper unipotent subgroup of `GL_r(K_w)`, the
  composite of `j w` with `kpComplexPlaceLinearEquiv` is the canonical lift
  `kpLocalUpperUnipotentLift`. Both are homomorphic sections of the projection over the upper
  unipotent subgroup, and the Library realizes `kpLocalUpperUnipotentLift` as the default element
  of a `Unique` type of such sections.
- `kpAdeleSingle_inr_eq_infiniteAdditiveInclusion`: the adele supported at an infinite place `w`
  with component `x` is `infiniteAdditiveInclusion K w x`, so a condition on an additive character
  of `𝔸_K` stated through `infiniteAdditiveInclusion` (as in Corollary II.2.4) applies to its
  restriction along `kpAdeleSingle`.
- `upperUnipotent_two_eq_blockUnipotent`: an upper unipotent `2 × 2` matrix is the block unipotent
  matrix of block shape `(1, 1)` with its `(0, 1)` entry.
- `kpLocalUpperRootLift D hA v`: the homomorphism `x ↦ (lift of (1 x; 0 1))` from the additive
  group of `K_v` into the local cover, through `kpLocalUpperUnipotentLift`.
- `kpLocalUpperUnipotentLift_mem_kpRankTwoWhittakerLocalUnipotent` and
  `kpLocalUpperRootLift_spec`: these lifts lie in the local unipotent subgroup
  `kpRankTwoWhittakerLocalUnipotent D U v` cut out by a global unipotent lift family `U`, and the
  `(0, 1)` entry of the projection of the lift of `x` is `x`. This is the shape of the local
  parametrizations required by the product expansion
  `KPRankTwoEisensteinWhittakerProductStatement`.
- `kpLocalUpperRootLift_inr`: at a complex place `w`, the lift of `x` is `j w` applied to the
  transvection `(1 φ(x); 0 1)`, where `φ : K_w ≃+* ℂ` is
  `NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex`.
- `inversionRoot_revPerm_two_val`, `inversionRootRevPermTwoUnique`: the only root of `GL₂` made
  negative by the reversal permutation is `(0, 1)`, so the type of such roots has one element.
- `inversionCoordinates_symm_revPerm_two`: in rank two the matrix with inversion coordinates `x`
  for the reversal is the transvection `(1 x_p; 0 1)`.
- `permutation_revPerm_two_inv`: the reversal permutation matrix of `GL₂(ℂ)` is its own inverse.
- `kpComplexCoordinateJacquetIntegrand_two`: the integrand of `kpComplexCoordinateJacquetIntegral`
  in rank two is `conj(ψ_ℂ(x_p)) F(w₀ (1 x_p; 0 1))`, with `ψ_ℂ` the standard character
  `complexStandardCharacter` and `w₀` the reversal permutation matrix.
- `kpComplexPlaceMeasure w`: the measure `|dz ∧ dz̄|` (`complexStandardMeasure`) transported to
  `K_w` by `φ⁻¹`; `kpComplexPlaceMeasure_isAddHaarMeasure`: it is an additive Haar measure for the
  Borel structure.
- `kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_coordinate`: if `ψ = ψ_ℂ ∘ φ` on `K_w`, then
  `J(kpLocalUpperRootLift D hA (.inr w), ψ, kpComplexPlaceMeasure w, F̃, 1, j w (w₀), 1)`, for the
  genuine extension `F̃` of `F` through `j w`, equals `kpComplexCoordinateJacquetIntegral F`.
  The proof transports the integral to `ℂ` by `φ`, identifies `ℂ` with functions on the
  one-point type of inversion roots (`measurePreserving_funUnique`), and compares integrands
  pointwise using `kpLocalUpperRootLift_inr`, `kpGenuineExtension_splitting` and
  `ψ(-x) = conj(ψ_ℂ(φ x))`.
- `exists_kpComplexPlaceMeasure_map_mulLeft`: for `b ≠ 0` in `K_w`, multiplication by `b` maps
  `kpComplexPlaceMeasure w` to `cμ • kpComplexPlaceMeasure w` with `cμ` finite and nonzero
  (`exists_map_mulLeft_eq_smul` on `ℂ` for `φ(b)`, transported by `φ⁻¹`).
- `kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_mul_coordinate`: let `F` lie in the principal
  series `principalSeries ℂ 2 χ`, `ψ = ψ_ℂ ∘ φ`, `b ≠ 0` in `K_w` with `β = φ(b)`, and
  `(kpComplexPlaceMeasure w).map (b ·) = cμ • kpComplexPlaceMeasure w`. Then for `ζ₁, ζ₂ ∈ A` and
  `d ∈ (ℂˣ)²`, the Jacquet integral for the character `x ↦ ψ(b x)` at the left translate
  `η = inl(ζ₁) j_w(diag(d))` and at `(inl(ζ₂) j_w(diag(β, 1)))⁻¹` equals

  `ε(ζ₁) χ(d) · ε(ζ₂⁻¹) χ(diag(1, β⁻¹)) · cμ · kpComplexCoordinateJacquetIntegral F`,

  where `χ(·)` is `principalSeriesCharacter ℂ 2 χ`. With `m = inl(ζ₂) j_w(diag(β, 1))`, conjugation
  by `m` sends `u(x)` to `u(b x)` (`diagonalUnits_mul_transvectionUnit_mul_inv`), and
  `j_w(w₀) m⁻¹ j_w(w₀)⁻¹ = inl(ζ₂⁻¹) j_w(diag(1, β⁻¹))` because `w₀ diag(β, 1)⁻¹ w₀⁻¹ =
  diag(1, β⁻¹)`; the statement follows from
  `kpRankTwoWhittakerLocalJacquetIntegral_left_mul_scale`,
  `kpGenuineExtension_inl_mul_splitting_diagonal_mul` and
  `kpRankTwoWhittakerLocalJacquetIntegral_inr_eq_coordinate`.
