# Finite vectors and Lie actions of a tensor product with a matrix action

Let `σ : G →* Matrix ι ι ℂ` be a matrix action of a group `G`, with `ι` a finite index type, and let `π : G →* (E →L[ℂ] E)` be an action on a complex inner product space `E`. The module `Langlands.Representation.Archimedean.MatrixTensorAction` builds the tensor product action `matrixTensorAction σ π` on the `ℓ²` space `H = PiLp 2 (fun _ : ι => E)` of `ι`-tuples of vectors of `E`. Its `i`-th coordinate is `((σ ⊗ π)(g) x) i = ∑ j, σ g i j • π g (x j)`.

This module describes, for a subgroup `K` of `G`, the `K`-finite vectors of `σ ⊗ π` and a Lie algebra action on them. The Lie algebra action is the usual tensor product `X ↦ dσ(X) ⊗ 1 + 1 ⊗ ξ(X)` of Lie algebra actions. The module also proves the product rule that makes it a derivative of `σ ⊗ π` along curves. These are standard facts about tensor products with a finite-dimensional representation, written out in coordinates. The `K`-finite vectors are those of the Library's `continuousFinite`: a vector whose `K`-orbit spans a finite-dimensional subspace.

## Operators on tuples

Let `M` be a complex vector space.

- `matrixCoordOperator : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ (ι → M)` sends a matrix `a` to the operator `(a f) i = ∑ j, a i j • f j` (`matrixCoordOperator_apply`). It is multiplicative (`matrixCoordOperator_mul`).
- `coordwiseOperator : Module.End ℂ M →ₗ[ℂ] Module.End ℂ (ι → M)` applies an operator in every coordinate (`coordwiseOperator_apply`). It is multiplicative (`coordwiseOperator_mul`).
- `matrixCoordOperator_mul_coordwiseOperator`: the two kinds of operators commute.

`matrixTensorLie dσ ξ : L →ₗ⁅ℂ⁆ Module.End ℂ (ι → M)` is defined for a complex Lie algebra `L`, a Lie algebra homomorphism `dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ` and a Lie algebra homomorphism `ξ : L →ₗ⁅ℂ⁆ Module.End ℂ M`. It sends `X` to `matrixCoordOperator (dσ X) + coordwiseOperator (ξ X)`, so that `(matrixTensorLie dσ ξ X f) i = ∑ j, dσ X i j • f j + ξ X (f i)` (`matrixTensorLie_apply`). It preserves brackets: expanding `[A + B, A' + B']`, where `A, A'` are matrix operators and `B, B'` are coordinatewise operators, the mixed terms cancel because the two kinds of operators commute. Multiplicativity of both maps then gives `[A, A'] + [B, B']`.

## `K`-finite vectors

Let `VT` be the `K`-finite vectors of `σ ⊗ π` restricted to `K`, and `VB` the `K`-finite vectors of `π` restricted to `K`.

- `mem_continuousFinite_matrixTensorAction_coord`: every coordinate `v j` of a vector `v ∈ VT` lies in `VB`. Write `O` for the span of the `K`-orbit of `v`. The vectors `π k (v j)` all lie in the finite-dimensional subspace `S = ∑ l, proj_l(O)` of `E`, because `π k (v j) = ∑ l, σ(k⁻¹) j l • ((σ ⊗ π)(k) v) l`. This identity holds because `∑ l, σ(k⁻¹) j l * σ k l m` is the `(j, m)` entry of the identity matrix.
- `mem_continuousFinite_matrixTensorAction_of_coord`: a vector of `H` all of whose coordinates lie in `VB` lies in `VT`. Every translate `(σ ⊗ π)(k) v` is a sum of the vectors `σ k i j • piInclude i (π k (v j))`. Here `piInclude i` is the Library's inclusion of `E` as coordinate `i`. These vectors lie in the finite-dimensional subspace `∑ i, ∑ j, piInclude i (O_j)`, where `O_j` is the span of the `K`-orbit of `v j`.
- `matrixTensorFiniteEquiv σ π K : VT ≃ₗ[ℂ] (ι → VB)` is the resulting linear equivalence, which takes a vector to its tuple of coordinates (`coe_matrixTensorFiniteEquiv_apply`, `coe_matrixTensorFiniteEquiv_symm_apply`).

## The tensor Lie action on `K`-finite vectors

`matrixTensorFiniteLie σ π K dσ ξ : L →ₗ⁅ℂ⁆ Module.End ℂ VT` is defined for a Lie algebra homomorphism `dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ` and a Lie algebra homomorphism `ξ : L →ₗ⁅ℂ⁆ Module.End ℂ VB`. It transports `matrixTensorLie dσ ξ` from `ι → VB` to `VT` by conjugation with `matrixTensorFiniteEquiv` (Mathlib's `LinearEquiv.lieConj`). In coordinates (`coe_matrixTensorFiniteLie_apply`),

`(matrixTensorFiniteLie σ π K dσ ξ X v) i = ∑ j, dσ X i j • v j + ξ X (v i)`.

## Derivatives along curves

Let `c : ℝ → G` be any function with `c 0 = 1`; no topology on `G` is needed, since only the composite curves in `ℂ` and in `E` are differentiated.

- `hasDerivAt_matrixTensorAction`: suppose each matrix entry `t ↦ σ (c t) i j` has derivative `A i j` at `0`. Suppose also that, for a vector `x ∈ H`, each coordinate curve `t ↦ π (c t) (x j)` has derivative `w j` at `0`. Then `t ↦ (σ ⊗ π)(c t) x` has derivative `(∑ j, A i j • x j + w i)_i` at `0`. Proof: each coordinate is the finite sum `∑ j, σ (c t) i j • π (c t) (x j)`. Mathlib's product rule `HasDerivAt.smul` and `HasDerivAt.sum` apply to it. At `t = 0` we have `σ 1 = 1` and `π 1 = 1`, so only the diagonal term of the sum of `σ (c 0) i j • w j` survives. The coordinatewise derivative is assembled with `hasDerivAt_pi` and transported to `H` by the continuous linear equivalence `PiLp.continuousLinearEquiv`.
- `hasDerivAt_matrixTensorFiniteLie`: suppose `dσ X` is the matrix of derivatives of the entries of `σ` along `c`. Suppose also that `ξ X v` is the derivative of `t ↦ π (c t) v` at `0` for every `v ∈ VB`. Then, for every `v ∈ VT`, the derivative of `t ↦ (σ ⊗ π)(c t) v` at `0` is `matrixTensorFiniteLie σ π K dσ ξ X v`. This is the previous statement together with the coordinate formula for `matrixTensorFiniteLie`, applied with `w j = ξ X (v j)`.
