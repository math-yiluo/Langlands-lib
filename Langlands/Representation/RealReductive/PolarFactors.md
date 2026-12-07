# Polar factors in a linear real reductive group

The module `Langlands.Representation.RealReductive.PolarFactors` realizes a linear real
reductive group `R : Langlands.RealReductive.RealReductiveGroup 𝔸 G` by real matrices in
which the involution `†` becomes the transpose. With this realization it proves the polar
decomposition `g = k a` inside `G`, with `k` in the Cartan fixed subgroup
`R.maximalCompact` and `a` positive definite, and the compactness of `R.maximalCompact`.

## Source and route

N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988
(`wallach-1988-real-reductive-groups-i`), 2.1.5, printed p. 44 (PDF p. 64). Wallach
sets `K₀ = {g ∈ G₀ : θ(g) = g} = G₀ ∩ O(n)`, "hence compact", and proves the Lemma that
`K₀ × 𝔭 → G₀`, `(k, X) ↦ k exp X`, is a surjective diffeomorphism. For surjectivity he
writes `g = u exp X` with `u` orthogonal and `X` self-adjoint. The defining polynomials
`f_j` of the group vanish at `exp 2mX` for `m = 1, 2, …`, hence at `exp tX` for every real
`t`, and he concludes `u ∈ G₀`. This module carries out the same steps for the Library's
structure, where Wallach's matrices `M_n(ℝ)` with the transpose are replaced by a
finite-dimensional real algebra `𝔸` with a positive involution `†`. The page
`Langlands/Representation/RealReductive/Basic.md` gives the dictionary between the two
settings. The proof here has three steps:

1. The left regular representation of `𝔸`, in a basis orthonormal for a positive
   definite trace form of `†`, turns `†` into the transpose.
2. In this realization the hull of `R` is cut out by polynomials in the matrix entries
   and in the entries of the inverse. The Library's interpolation result
   `Langlands.Group.AlgebraicPolar.positivePower_mem` therefore keeps all real powers
   of a positive definite element of the hull inside the hull. This is Wallach's
   `f_j(exp tX) = 0`.
3. Wallach passes from the hull to `G₀` with the words "But then `u ∈ G₀`". Here this step
   uses that the image of `G` is an open subgroup of the hull: a real power `P(r)` is the
   `2^m`-th power of `P(r / 2^m)`, which lies in the image of `G` once `m` is large,
   because `P(r / 2^m) → P(0) = 1`.

The trace form is the symmetrized form `B(x, y) = Tr(L_{x† y}) + Tr(L_{y† x})`, not
`Tr(L_{x† y})` itself. Symmetry of the latter would require `Tr(L_z) = Tr(R_z)`, and the
symmetrization removes the need for that identity. `B` has all the properties used:
it is bilinear, symmetric, and positive definite (`B(x, x) = 2 Tr(L_{x† x})`, positive for
`x ≠ 0` by the positivity of `†`), and left multiplication by `a` has adjoint left
multiplication by `a†`.

## Definitions

- `Langlands.RealReductive.regularTrace 𝔸 : 𝔸 →ₗ[ℝ] ℝ`, `x ↦ Tr_{𝔸/ℝ}(L_x)`, the trace of
  left multiplication (`regularTrace_apply`).
- `Langlands.RealReductive.involutionTraceForm σ : LinearMap.BilinForm ℝ 𝔸`, for an
  involution `σ : Langlands.Shimura.AlgebraInvolution ℝ 𝔸`, the form
  `B(x, y) = Tr(L_{σ(x) y}) + Tr(L_{σ(y) x})` (`involutionTraceForm_apply`).
- `RealReductiveGroup.regularBasis R : Module.Basis (Fin (Module.finrank ℝ 𝔸)) ℝ 𝔸`, a
  basis orthonormal for `involutionTraceForm R.dagger` (`regularBasis_orthonormal`),
  chosen by `Classical.choose`. Only its orthonormality is used.
- `RealReductiveGroup.regularRealization R : 𝔸 →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ`, with
  `n = Module.finrank ℝ 𝔸`, is `Algebra.leftMulMatrix R.regularBasis`, the left regular
  representation in that basis.
- `RealReductiveGroup.regularUnits R : 𝔸ˣ →* GL (Fin n) ℝ` is the map induced on units
  (`Units.map`).
- `RealReductiveGroup.regularHull R : Subgroup (GL (Fin n) ℝ)` is the image of `R.hull`
  under `regularUnits`.
- `RealReductiveGroup.matrixRealization R : G →* GL (Fin n) ℝ` is the composite
  `regularUnits ∘ R.toUnits`.

## Results

The trace form, for a real algebra `𝔸` and an involution `σ`:

- `involutionTraceForm_comm`: `B(x, y) = B(y, x)`.
- `involutionTraceForm_mul_left`: `B(a x, y) = B(x, σ(a) y)`.
- `involutionTraceForm_self_pos`: if `σ.IsPositive` and `x ≠ 0` then `0 < B(x, x)`.
- `repr_eq_involutionTraceForm`: in a `B`-orthonormal basis `b`, the `i`-th coordinate of
  `y` is `B(b i, y)`.
- `leftMulMatrix_involution`: in a `B`-orthonormal basis,
  `Algebra.leftMulMatrix b (σ x) = (Algebra.leftMulMatrix b x)ᵀ`. The `(i, j)` entry on the
  left is `B(b i, σ(x) b j) = B(x b i, b j) = B(b j, x b i)`, the `(j, i)` entry of the
  matrix of `x`.
- `exists_involutionTraceForm_orthonormal` (for finite-dimensional `𝔸` and positive `σ`):
  an orthonormal basis indexed by `Fin (Module.finrank ℝ 𝔸)` exists. Mathlib's
  `LinearMap.BilinForm.exists_orthogonal_basis` gives an orthogonal basis `v`; each `v i`
  is divided by `√B(v i, v i)`, which is positive.

Polynomial functions of invertible matrices, in the coordinates
`Langlands.GroupScheme.GeneralLinear.values` (the entries of `M` and of `M⁻¹`):

- `exists_eval_values_eq_entry`, `exists_eval_values_eq_inverseEntry`: a real-linear function
  of `M`, respectively of `M⁻¹`, is the evaluation of a polynomial, namely
  `∑ ℓ(E_ij) X_ij`, where `E_ij` is the matrix unit (`Matrix.single i j 1`).
- `exists_eval_values_eq_polynomialFunction`: for a linear map `ψ` from matrices to `𝔸` and
  `p ∈ Langlands.RealReductive.polynomialFunctions 𝔸`, the function `M ↦ p (ψ M)` is the
  evaluation of a polynomial. The proof is by induction over the generators of
  `polynomialFunctions` (linear functionals, constants, sums, products).
- `isPolynomiallyDefined_of_forall_eq_zero`: a subgroup of `GL n ℝ` that is the common zero
  set of a family of such functions is
  `Langlands.Group.AlgebraicMatrixPowers.IsPolynomiallyDefined`.

Real powers (`Langlands.Group.AlgebraicPolar.positivePower`, for any `RCLike` field):

- `continuous_diagonalPower`, `Langlands.Group.AlgebraicPolar.continuous_positivePower`: the powers depend continuously on
  the real exponent, in the topology of `GL n 𝕜`.
- `positivePower_zero`: `P(0) = 1` (from `P(0) = P(0 + 0) = P(0) P(0)`).
- `positivePower_natCast_mul`: `P(m s) = P(s)^m` for `m : ℕ`.

The realization, for `R : RealReductiveGroup 𝔸 G`:

- `regularRealization_injective`, `regularRealization_dagger`
  (`regularRealization (x†) = (regularRealization x)ᵀ`), `regularRealization_dagger_eq_star`,
  and `regularUnits_dagger` (`regularUnits (u†) = star (regularUnits u)`).
- `isClosedEmbedding_regularUnits`: `regularUnits` is a closed embedding. The linear
  injection `regularRealization` of the finite-dimensional space `𝔸` is a closed embedding
  (`LinearMap.isClosedEmbedding_of_injective`, with the normed structure
  `Langlands.RealReductive.moduleNormedRing` inducing the module topology of `𝔸`), and
  Mathlib's `Topology.IsClosedEmbedding.units_map` passes this to units.
- `isPolynomiallyDefined_regularHull`: `regularHull` is polynomially defined. Let `ψ` be a
  linear left inverse of `regularRealization`. An invertible matrix `M` lies in
  `regularHull` exactly when `regularRealization (ψ M) = M`,
  `regularRealization (ψ M⁻¹) = M⁻¹`, and `p (ψ M) = 0` for every `p ∈ R.equations`. For the
  converse, the first two equations and the injectivity of `regularRealization` make
  `ψ M` a unit of `𝔸` with inverse `ψ M⁻¹`, and the last makes it an element of the hull.
  All these conditions are polynomial by the results above.
- `star_mem_regularHull`: `regularHull` is closed under transpose, because the hull is
  `†`-stable (`R.dagger_mem_hull`).
- `isClosedEmbedding_matrixRealization`, `matrixRealization_range_le` (the image of `G`
  lies in `regularHull`), and `exists_matrixRealization_eq_star` (the image of `G` is closed
  under transpose, by `R.dagger_mem_range`).
- `unitarySubgroup_matrixRealization`: the inverse image of the orthogonal group,
  `Langlands.Group.MatrixPolarCompact.unitarySubgroup R.matrixRealization`, is
  `R.maximalCompact`. The matrix of `g` is orthogonal exactly when
  `regularRealization ((toUnits g)† toUnits g) = 1`, which by injectivity is the
  characterization `RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self`.
- `isCompact_maximalCompact`: `R.maximalCompact` is compact. It is the inverse image of
  the compact orthogonal group under the closed embedding `matrixRealization`
  (`Langlands.Group.MatrixPolarCompact.isCompact_unitarySubgroup`). This is Wallach's
  `K₀ = G₀ ∩ O(n)`.
- `positivePower_mem_range`: if `N` lies in the image of `G` and `N` is positive definite,
  then `positivePower N hN r` lies in the image of `G` for every real `r`.
  1. All powers `P(s)` lie in `regularHull` (`positivePower_mem`).
  2. `R.isOpen_range` and the embedding `regularUnits` give an open set `V` of
     `GL (Fin n) ℝ` such that an element `h` of the hull has `regularUnits h ∈ V` exactly
     when `h` lies in the image of `G`. In particular `1 ∈ V`.
  3. Since `P(r / 2^m) → P(0) = 1`, some `P(r / 2^m)` lies in `V`. It is
     `regularUnits h` for some `h` in the hull, so `h = toUnits g₁` for some `g₁ : G`.
  4. Then `P(r) = P(r / 2^m)^(2^m)` is the image of `g₁^(2^m)`.
- `exists_polar`: every `g : G` is `k * a` with `k ∈ R.maximalCompact` and the matrix of
  `a` positive definite. Let `M` be the matrix of `g`. Then `star M * M` is positive
  definite and lies in the image of `G`. Its square root `positivePower (star M * M) _ (1/2)`
  is the matrix of some `a : G`, and `k = g a⁻¹` has orthogonal matrix because
  `aᵀ a = a a = Mᵀ M` (`Units.mul_inv_mem_unitary`).
