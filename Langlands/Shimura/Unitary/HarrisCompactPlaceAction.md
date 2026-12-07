# The compact places of the Harris norm-one group through a highest-weight model

Let `HarrisUnitaryGroup n I d` be the unitary group of `harrisArchimedeanInvolution n I d` on `∏_{i ∈ I} M_n(ℂ)`. At the distinguished place `d` the involution has signature `(n - 1, 1)`. At every other place it is `x ↦ x*` (`signatureAdjoint_self_apply`), so there the coordinate of a norm-one element is a unitary matrix. This module lets the norm-one group act through these coordinates by the determinant-twisted highest-weight model `hwTwist e c` of `GL_n(ℂ)^{I₀}`, where `I₀ = {i : I // i ≠ d}`. It changes the basis so that the action is unitary and gives the differential of the action. It also proves that the values span all matrices.

Mathematically, this is the restriction of an irreducible rational representation of `GL_n(ℂ)^{I₀}` to the compact group `U(n)^{I₀}`. That restriction stays irreducible by Weyl's unitary trick, and it is unitary for an invariant inner product. Here the invariant inner product comes from averaging over the compact image. Irreducibility is proved through the Lie algebra: `𝔲(n) ⊗ ℂ = 𝔤𝔩_n(ℂ)`. The proofs are written for this module.

## Continuity of the model

- `Langlands.Representation.GLHighestWeight.continuous_hwTwist`: for a finite index type `J`, `hwTwist e c : (J → GL_n(ℂ)) →* GL_{hwDim e}(ℂ)` is continuous. By `hwTwist_val_apply`, each entry is a product of integral powers of determinants, which do not vanish, times a rational polynomial in the matrix entries. Continuity of the inverse follows from `map_inv`.

## The coordinates at the compact places

The section variables are `n : ℕ`, a finite type `I` with decidable equality, and `d : I`. The group `G = HarrisUnitaryGroup n I d` carries the subspace topology of the units of `∏_{i ∈ I} M_n(ℂ)`.

- `harrisUnitary_coord_mem_unitaryGroup`: for `g : G` and `i ≠ d`, the coordinate `g i` lies in `Matrix.unitaryGroup (Fin n) ℂ`. The unitary condition `g · σ(g) = 1` at the place `i` reads `g i · (g i)* = 1`.
- `harrisCompactPlaceUnitary : G →* (I₀ → U(n))` sends `g` to its coordinates at the places other than `d` (`continuous_harrisCompactPlaceUnitary`).
- `harrisCompactPlaceUnits : G →* (I₀ → GL_n(ℂ))` is the same map with values in invertible matrices. Its value at `i` has underlying matrix `g i` (`harrisCompactPlaceUnits_val`), and it is continuous (`continuous_harrisCompactPlaceUnits`).

## The unitarized action

Fix `e : I₀ → Fin n → ℕ` and `c : I₀ → ℤ`.

- `harrisCompactPlaceBasis e c : GL_{hwDim e}(ℂ)` is a basis change `Q` such that `Q · hwTwist e c (u) · Q⁻¹` is unitary for every `u : I₀ → U(n)`. The image `η(U(n)^{I₀})` of `η = hwTwist e c` restricted to unitary tuples is compact, since `U(n)` is compact (`Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup`) and `η` is continuous. `Langlands.Group.DenseCompactForm.exists_posDef_invariant` gives a positive definite `H` with `b* H b = H` for all `b` in the image. `Langlands.Group.StarPolarCyclic.exists_eq_star_mul_self_of_posDef` writes `H = Q* Q`, and then `(Q b Q⁻¹)* (Q b Q⁻¹) = 1`. The same construction is used for the dual ball Levi in `Langlands.Shimura.Unitary.HarrisBallDualLeviAction`.
- `harrisCompactPlaceAction e c : G →* Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ` is `g ↦ Q · hwTwist e c (harrisCompactPlaceUnits g) · Q⁻¹` (`harrisCompactPlaceAction_apply`).
- `harrisCompactPlaceAction_mem_unitaryGroup`: every value is a unitary matrix.
- `continuous_harrisCompactPlaceAction`: the action is continuous.
- `harrisCompactPlaceAction_eq_of_coord`: the value at `g` depends only on the coordinates of `g` at the places other than `d`. `harrisCompactPlaceAction_eq_one`: it is `1` when all these coordinates are `1`.

## The differential

- `harrisCompactPlaceLie e c : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ` sends `X` to `Q · hwTwistLie e c (X|_{I₀}) · Q⁻¹`, where `X|_{I₀}` is the family of components of `X` at the places other than `d` (`harrisCompactPlaceLie_apply`). Both sides carry commutator brackets. Linearity comes from `hwTwistLieHom`, and the bracket from `hwTwistLie_commutator` with `Q⁻¹ Q = 1`.
- `hasDerivAt_harrisCompactPlaceAction`: if `γ` is a tangent curve of `G` with tangent `X` (`IsHarrisUnitaryTangent γ X`), then each entry `t ↦ harrisCompactPlaceAction e c (γ t) j l` has derivative `harrisCompactPlaceLie e c X j l` at `0`. The curve `t ↦ harrisCompactPlaceUnits (γ t)` passes through `1` at `0` with velocity `X|_{I₀}`. `hasDerivAt_hwTwist` then differentiates the model, and conjugation by `Q` is a finite sum of constant multiples of entries.

## Tensor products

Let `π : G →* (E →L[ℂ] E)` act on a complex inner product space `E`. Let `K = harrisUnitaryCompact n I d`, and let `ξ` be a Lie action on the `K`-finite vectors of `π`. The tensor product `matrixTensorAction (harrisCompactPlaceAction e c) π` acts on `PiLp 2 (Fin (hwDim e) → E)`, and `matrixTensorFiniteLie … (harrisCompactPlaceLie e c) ξ` is the Lie action `harrisCompactPlaceLie ⊗ 1 + 1 ⊗ ξ` on its `K`-finite vectors (module `Langlands.Representation.Archimedean.MatrixTensorFiniteVectors`).

- `hasDerivAt_harrisCompactPlace_matrixTensorFiniteLie`: along a tangent curve `γ` with tangent `Y`, if `ξ Y` is the derivative of `π` along `γ` on the `K`-finite vectors, then the tensor Lie action at `Y` is the derivative of the tensor product along `γ`. This is `hasDerivAt_matrixTensorFiniteLie` together with `hasDerivAt_harrisCompactPlaceAction`.
- `isHarrisUnitaryExponentialDifferential_matrixTensorAction`: if `ξ` is an exponential differential of `π` (`IsHarrisUnitaryExponentialDifferential`), then the tensor Lie action is an exponential differential of the tensor product. The curves `harrisUnitaryExpCurve X hX` are tangent to `X` (`isHarrisUnitaryTangent_expCurve`).

## The values span all matrices

- `isIrreducibleFamily_harrisCompactPlaceAction`: the only subspaces of `ℂ^{hwDim e}` invariant under every `harrisCompactPlaceAction e c g` are `0` and the whole space (`UnitarizabilityContinuation.IsIrreducibleFamily`). Let `S` be invariant.
  1. Let `Z : I₀ → M_n(ℂ)` have skew-Hermitian components. Then `Z` extended by `0` at `d` lies in the real form `harrisUnitaryRealForm n I d`, and its exponential curve is a tangent curve. For `x ∈ S` the curve `t ↦ harrisCompactPlaceAction e c (γ t) *ᵥ x` stays in `S`. A finite-dimensional subspace is closed, so the derivative `harrisCompactPlaceLie e c X *ᵥ x` also lies in `S`, as a limit of difference quotients.
  2. The subspace `W = {w | Q *ᵥ w ∈ S}` is therefore invariant under `hwTwistLie e c Z` for skew-Hermitian `Z`. Every `Z` is `A + i B` with `A = (Z - Z*)/2` and `B = -i (Z + Z*)/2` skew-Hermitian. Since `hwTwistLie e c` is `ℂ`-linear, `W` is invariant under every `hwTwistLie e c Z`.
  3. `hwTwistLie_irreducible` gives `W = 0` or `W = ⊤`, hence `S = 0` or `S = ⊤`, since `Q` is invertible.
- `span_range_harrisCompactPlaceAction`: the values of `harrisCompactPlaceAction e c` span all of `Matrix (Fin (hwDim e)) (Fin (hwDim e)) ℂ`. Burnside's theorem, in the form `Langlands.Plancherel.FiniteMatrixOpenness.matrix_irreducible_iff_adjoin_eq_top`, shows that the values generate all matrices as an algebra. The values form a multiplicative submonoid containing `1`, so the algebra they generate is their linear span (`Algebra.adjoin_eq_span`).
