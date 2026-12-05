# Finite vectors and the Lie action on a multiplicity space

Module `Langlands.Representation.Archimedean.IsotypicMultiplicityFiniteVectors` (namespace
`Langlands.Archimedean`). It builds on `IsotypicMultiplicitySpace`, which realizes the
`K`-intertwiners from a matrix representation `τ` of a subgroup `K` to a representation `π` of
`G` as the closed subspace `multiplicitySpace π K τ` of the Hilbert sum `E^m`, with an action
`multiplicityAction π K τ j hcomm` of a group `A` whose image commutes with `K`. The file proves
three groups of results.

1. A finite-dimensional `π(K)`-stable subspace `F` of `E` with an orthonormal basis gives a
   matrix representation of `K` (its matrix type), unitary and irreducible under sufficient
   conditions stated below, and the tuples of its multiplicity space correspond to the linear
   maps that intertwine `π(K)` on `F`.
2. For subgroups `K₀ ≤ G` and `K₁ ≤ A`, the `K₁`-finite tuples of the multiplicity space and the
   tuples with `K₀`-finite coordinates are compared.
3. A Lie algebra action on the `K₀`-finite vectors of `E` that commutes with `π(K)` acts
   coordinatewise on the `K₁`-finite tuples. Derivatives of orbit maps pass from `E` to the
   multiplicity space, and the `K₁`-finite tuples form a `(𝔤, K)`-module in the sense of
   `HarishChandraPair.IsGKModule` under the stated hypotheses.

All hypotheses below are sufficient conditions; none is claimed to be necessary.

## Mathematical origin

When the images of `A` and `K` commute, the `τ`-isotypic part of `π` is `τ ⊗ Hom_K(τ, π)` and
`A` acts on the second factor; this is the standard decomposition of a representation of a
product along an irreducible representation of one factor. Here `Hom_K(τ, π)` is realized by
tuples: a `K`-intertwiner from `ℂ^m` to `E` is determined by the images `x_j` of the standard
basis vectors, and the intertwining condition is `π(k) x_j = ∑_i τ(k)_{ij} x_i`. The file
supplies the finite-dimensional and infinitesimal parts of this picture: a `K`-type `τ` can be
taken to be the matrix type of a concrete subspace `F`, and the `(𝔤, K)`-module structure of
`π` restricts to one on the multiplicity space.

## Setting

`π : G →* (E →L[ℂ] E)` is a representation of a group `G` on a complex inner product space `E`
(`NormedAddCommGroup E`, `InnerProductSpace ℂ E`; no completeness is assumed), and
`K : Subgroup G`.

## Matrix types of subspaces

`F : Submodule ℂ E` has an orthonormal basis `b : OrthonormalBasis (Fin m) ℂ F`, and
`hF : ∀ k v, v ∈ F → π k v ∈ F` states that `F` is `π(K)`-stable.

- `eq_sum_inner_smul_of_mem`: `v = ∑_i ⟪b_i, v⟫ b_i` for `v ∈ F`. `inner_basis_basis`:
  `⟪b_i, b_j⟫ = δ_{ij}`.
- `subspaceMatrix π K b k`: the matrix `(⟪b_i, π(k) b_j⟫)_{ij}`. `apply_basis_eq_sum`: if `F` is
  stable, `π(k) b_j = ∑_i subspaceMatrix π K b k i j • b_i`.
- `subspaceMatrixHom π K b hF : K →* Matrix (Fin m) (Fin m) ℂ`: the matrix type of `F`, the same
  matrices as a monoid homomorphism (`subspaceMatrixHom_apply`, `apply_basis_eq_sum_hom`).
- `subspaceMatrixHom_mem_unitaryGroup`: if `⟪π(k) v, π(k) w⟫ = ⟪v, w⟫` for all `k ∈ K` and
  `v, w ∈ E`, then every `subspaceMatrixHom π K b hF k` is a unitary matrix.
- `subspaceSynthesis b : (Fin m → ℂ) →ₗ[ℂ] E`, `v ↦ ∑_i v_i b_i`
  (`subspaceSynthesis_apply`); it is injective (`subspaceSynthesis_injective`), has image in `F`
  (`subspaceSynthesis_mem`), and intertwines the matrix type with `π`:
  `π(k) (∑_i v_i b_i) = subspaceSynthesis b (subspaceMatrixHom π K b hF k *ᵥ v)`
  (`apply_subspaceSynthesis`).
- `subspaceMatrixHom_irreducible`: if every `π(K)`-stable subspace `S ≤ F` is `⊥` or `F`, then
  every subspace `W` of `Fin m → ℂ` stable under all `subspaceMatrixHom π K b hF k` is `⊥` or `⊤`.
- `subspaceEval b x : E →ₗ[ℂ] E` for a tuple `x ∈ PiLp 2 (fun _ : Fin m => E)`:
  `y ↦ ∑_j ⟪b_j, y⟫ x_j` (`subspaceEval_apply`), so `subspaceEval b x b_j = x_j`
  (`subspaceEval_basis`). It is defined on all of `E` and is meant to be used on `F`.
- `subspaceEval_apply_action`: if `x ∈ multiplicitySpace π K (subspaceMatrixHom π K b hF)`, then
  `subspaceEval b x (π(k) y) = π(k) (subspaceEval b x y)` for `k ∈ K` and `y ∈ F`.
- `mem_multiplicitySpace_of_intertwining`: if a linear map `T : E →ₗ[ℂ] E` satisfies
  `T(π(k) y) = π(k) (T y)` for `k ∈ K` and `y ∈ F`, then the tuple `(T b_j)_j` lies in
  `multiplicitySpace π K (subspaceMatrixHom π K b hF)`.
- `subspaceEval_eq_of_mem`: for every linear map `T`, `subspaceEval b (T b_j)_j y = T y` for
  `y ∈ F`.

## Finite vectors

Let `τ : K →* Matrix (Fin m) (Fin m) ℂ`, let `A` be a group with `j : A →* G` and
`hcomm : ∀ a k, j a * k = k * j a`, and let `K₀ : Subgroup G` and `K₁ : Subgroup A`. Finite
vectors are those of `continuousFinite` (module `ContinuousFiniteVectorsGKModule`): vectors
whose orbit spans a finite-dimensional subspace. The `K₀`-finite vectors of `E` are
`continuousFinite (π.comp K₀.subtype)`, and the `K₁`-finite tuples of the multiplicity space are
`continuousFinite ((multiplicityAction π K τ j hcomm).comp K₁.subtype)`.

- `coord_mem_continuousFinite`: assume `hgen : ∀ k ∈ K₀, ∃ a ∈ K₁, ∃ c ∈ K, k = j a * c`. Then
  every coordinate `x_i` of a `K₁`-finite tuple `x` of the multiplicity space is `K₀`-finite.
- `mem_continuousFinite_of_coord`: assume `hj : ∀ a ∈ K₁, j a ∈ K₀`. Then a tuple of the
  multiplicity space whose coordinates are all `K₀`-finite is `K₁`-finite.

## The Lie action

Let `L` be a complex Lie algebra and assume `hgen` and `hj` as above. Let
`πV : L →ₗ⁅ℂ⁆ Module.End ℂ V₀` be a Lie algebra homomorphism, where `V₀` is the space of
`K₀`-finite vectors of `E`, and assume that it commutes with `π(K)` in the form
`hπV : ∀ k Y v w, (w : E) = π k v → (πV Y w : E) = π k (πV Y v)` for `k ∈ K`, `Y ∈ L` and
`v, w ∈ V₀`. Let `P₁` be the space of `K₁`-finite tuples of the multiplicity space.

- `finiteCoord hgen i : P₁ →ₗ[ℂ] V₀`: the `i`-th coordinate as a `K₀`-finite vector
  (`finiteCoord_coe`). `ext_finiteCoord`: two elements of `P₁` with the same coordinates are
  equal.
- `lie_mem_multiplicitySpace`: for `Y ∈ L` and `x ∈ P₁`, the tuple `(πV(Y) x_i)_i` lies in the
  multiplicity space.
- `multiplicityLieOperator hgen hj πV hπV Y : Module.End ℂ P₁`: `x ↦ (πV(Y) x_i)_i`, which lies in
  `P₁` by `mem_continuousFinite_of_coord` (`finiteCoord_multiplicityLieOperator`).
- `multiplicityLieAction hgen hj πV hπV : L →ₗ⁅ℂ⁆ Module.End ℂ P₁`: these operators form a Lie
  algebra homomorphism (`finiteCoord_multiplicityLieAction`).
- `hasDerivAt_multiplicityAction`: let `γ : ℝ → A` and `Y ∈ L` be such that, for every `v ∈ V₀`,
  `t ↦ π(j(γ t)) v` has derivative `πV(Y) v` at `0` in the norm of `E`. Then for every `x ∈ P₁`,
  `t ↦ multiplicityAction π K τ j hcomm (γ t) x` has derivative `multiplicityLieAction … Y x` at
  `0` in the norm of the multiplicity space. No condition relates `γ` to `K₁`.
- `isGKModule_multiplicityFinite` (**main theorem**): let `A` carry a topology and let
  `P : HarishChandraPair K₁ L` be pair data. Assume
  - `hcont`: `a ↦ π(j a) v` is continuous on `A` for every `v ∈ E`;
  - `hderiv`: for every curve `γ : ℝ → K₁` and every `Y` with `P.IsTangent γ Y`, and every
    `v ∈ V₀`, `t ↦ π(j(γ t)) v` has derivative `πV(Y) v` at `0` in the norm of `E`;
  - `had`: for `a ∈ K₁`, `Y ∈ L` and `v, w ∈ V₀` with `w = π(j a) v`,
    `π(j a) (πV(Y) v) = πV(P.ad a Y) w`.

  Then `P.IsGKModule` holds for the restricted action of `K₁` on `P₁` and
  `multiplicityLieAction hgen hj πV hπV`.

## Proof

- Matrix types. `map_mul'` of `subspaceMatrixHom` expands `π(k') b_j` in the basis by
  `apply_basis_eq_sum` and uses linearity of the inner product. Unitarity: the conjugate
  transpose of the matrix of `k` is the matrix of `k⁻¹`, since
  `conj ⟪b_j, π(k) b_i⟫ = ⟪π(k) b_i, π(k) π(k⁻¹) b_j⟫ = ⟪b_i, π(k⁻¹) b_j⟫`; then
  `Matrix.mem_unitaryGroup_iff` follows from multiplicativity. Irreducibility: a stable subspace
  `W` maps under the injective intertwiner `subspaceSynthesis b` to a `π(K)`-stable subspace of
  `F`, which is `⊥` or `F`; injectivity gives `W = ⊥` or `W = ⊤`.
- Evaluation. `subspaceEval_apply_action` expands `y` in the basis, expands `π(k) b_l` by the
  matrix type, and uses the defining relation of the multiplicity space.
  `mem_multiplicitySpace_of_intertwining` rewrites `π(k) T b_j = T π(k) b_j` and expands
  `π(k) b_j`.
- Finite vectors. For `coord_mem_continuousFinite`, the orbit span of `x_i` under `K₀` lies in
  the sum over `l` of the images of the orbit span of `x` under the `l`-th coordinate map: for
  `k = j(a) c`, `π(k) x_i = π(j a) ∑_l τ(c)_{li} x_l = ∑_l τ(c)_{li} (π(j a) x)_l`. This sum is
  finite-dimensional (`Submodule.finite_iSup`). For `mem_continuousFinite_of_coord`, the orbit
  span of `x` under `K₁` lies in the tuples whose coordinates lie in the finite-dimensional sum
  `Z` of the `K₀`-orbit spans of the `x_i`; this space of tuples embeds linearly into
  `Fin m → Z`.
- Lie action. Membership in the multiplicity space: `π(k) x_i = ∑_l τ(k)_{li} x_l`, so `hπV`
  gives `π(k) πV(Y) x_i = πV(Y) ∑_l τ(k)_{li} x_l = ∑_l τ(k)_{li} πV(Y) x_l`. The Lie
  homomorphism identities hold coordinatewise because `πV` is a Lie homomorphism.
- Derivative. The coordinate functions have the required derivatives, so the function into the
  product `Fin m → E` has the tuple of derivatives (`hasDerivAt_pi`); composing with the
  continuous linear equivalence `PiLp.continuousLinearEquiv` gives the derivative in
  `PiLp 2 (fun _ : Fin m => E)`. Through `hasDerivAt_iff_tendsto_slope` and
  `tendsto_subtype_rng`, the slopes converge in the multiplicity space, whose norm is the
  restricted norm.
- Main theorem. It applies `HarishChandraPair.isGKModule_continuousFinite` to the restricted
  action of `K₁` on the multiplicity space. Continuity of `a ↦ multiplicityAction … a x` is
  checked coordinatewise from `hcont` through the induced topologies of the subtype and of
  `PiLp`; `hasDerivAt_multiplicityAction` gives the derivative condition, and `had` gives the
  `Ad`-compatibility coordinatewise.
