# Tensor products of an action with a finite-dimensional matrix action

Let `π` be an action of a group `G` on a complex inner product space `E` by continuous linear operators, and let `σ : G →* Matrix ι ι ℂ` be a matrix action, with `ι` a finite index type. This module builds the tensor product action `σ ⊗ π` on `ℂ^ι ⊗ E`, realized as the `ℓ²` space `H = PiLp 2 (fun _ : ι => E)` of `ι`-tuples of vectors of `E`. It proves the properties that a unitary representation used as a discrete series candidate needs: continuity, unitarity, topological irreducibility, admissibility, square-integrable coefficients and the action of scalar elements. Each property passes from `π` to `σ ⊗ π` under suitable hypotheses on `σ`. These are standard facts about tensor products with finite-dimensional unitary representations; the proofs below are written directly in coordinates.

## The operators `a ⊗ T`

`indexedMatrixTensorOperator a T` is the continuous operator on `H` whose `i`-th coordinate is `∑ j, a i j • T (x j)` (`indexedMatrixTensorOperator_apply`). It is assembled from its coordinate maps with the Library's `piAssemble`. The module proves the algebraic rules

- `indexedMatrixTensorOperator_one`: `1 ⊗ 1 = 1`;
- `indexedMatrixTensorOperator_mul`: `(a * b) ⊗ (S * T) = (a ⊗ S) * (b ⊗ T)`;
- `indexedMatrixTensorOperator_add_left`, `indexedMatrixTensorOperator_smul_left`, `indexedMatrixTensorOperator_zero_left`: linearity in the matrix.

Two formulas use the Library's coordinate inclusion `piInclude a : E →L[ℂ] H`, which puts a vector in coordinate `a` and zero elsewhere. `indexedMatrixTensorOperator_single_one` states that the matrix unit `E_{ab}` tensored with the identity sends `x` to `piInclude a (x b)`. `indexedMatrixTensorOperator_one_left_piInclude` states that `1 ⊗ T` sends `piInclude a v` to `piInclude a (T v)`.

`inner_indexedMatrixTensorOperator` shows that `a ⊗ T` preserves inner products when `a` is unitary and `T` preserves inner products. Expanding both sides in coordinates gives `∑ j, ∑ k, (∑ i, conj (a i j) * a i k) * ⟪x j, y k⟫`. The inner sum is the `(j, k)` entry of `star a * a = 1`.

## The action

`matrixTensorAction σ π : G →* (H →L[ℂ] H)` sends `g` to `σ g ⊗ π g`. It is a monoid homomorphism by `indexedMatrixTensorOperator_one` and `indexedMatrixTensorOperator_mul`, and `matrixTensorAction_apply` gives its coordinates. The following statements hold.

- `matrixTensorAction_scalar`: if `σ g = a • 1` and `π g` is multiplication by `b`, then `g` acts on `H` by `a * b`.
- `inner_matrixTensorAction`: if every `σ g` is a unitary matrix and every `π g` preserves inner products, then so does every `(σ ⊗ π)(g)`.
- `continuous_matrixTensorAction`: if `G` carries a topology, `σ` is continuous and the action map `G × E → E` of `π` is jointly continuous, then the action map `G × H → H` is jointly continuous. Each coordinate of the action map is a finite sum of products of a continuous matrix entry with the action map of `π` applied to a coordinate.

## Irreducibility

`isTopologicallyIrreducible_matrixTensorAction` shows that `σ ⊗ π` is topologically irreducible (Library definition `IsTopologicallyIrreducible`) under four hypotheses:

1. `ι` is nonempty;
2. the matrices `σ g` span all of `Matrix ι ι ℂ`;
3. each factor can be realized separately: for every `g` there is `g'` with `π g' = 1` and `σ g' = σ g`, and there is `g''` with `σ g'' = 1` and `π g'' = π g`;
4. `π` is topologically irreducible.

Hypothesis 3 holds when `G` is a product `G₁ × G₂` with `σ` factoring through `G₁` and `π` through `G₂`.

Proof. Let `W` be a closed invariant subspace of `H`. By hypotheses 2 and 3, `W` is stable under `a ⊗ 1` for every matrix `a`; the proof is an induction on the span. By hypothesis 3, `W` is also stable under `1 ⊗ π g` for every `g`. Fix an index `i₀`. The subspace `W₀ ⊆ E` of vectors `v` with `piInclude i₀ v ∈ W` is closed. It is `π`-invariant by `indexedMatrixTensorOperator_one_left_piInclude`, so it is `0` or `E`. If `W₀ = 0`, then every `x ∈ W` vanishes: applying `E_{i₀ j} ⊗ 1` to `x` gives `piInclude i₀ (x j) ∈ W`, so every coordinate `x j` lies in `W₀`. If `W₀ = E`, then every `piInclude i₀ v` lies in `W`. Applying `E_{j i₀} ⊗ 1` gives every `piInclude j v`, and every `x ∈ H` is the sum of the `piInclude j (x j)`. Nontriviality of `H` comes from a nonzero vector of `E` placed at `i₀`.

## Square-integrable coefficients

`memLp_matrixTensorAction_coeff` shows: let `G` carry a topology whose open sets are measurable, let `μ` be a measure on `G`, let `σ` be continuous with unitary values, and suppose every coefficient `g ↦ ⟪x, π g y⟫` of `π` lies in `L²(μ)`. Then every coefficient `g ↦ ⟪x, (σ ⊗ π)(g) y⟫` lies in `L²(μ)`. The coefficient equals `∑ i, ∑ j, σ g i j * ⟪x i, π g (y j)⟫`. Each entry of a unitary matrix has norm at most `1` (Mathlib's `entry_norm_bound_of_unitary`). The matrix entry `g ↦ σ g i j` is continuous, hence almost everywhere strongly measurable, and the coefficient `g ↦ ⟪x i, π g (y j)⟫` is almost everywhere strongly measurable because it lies in `L²(μ)`; the coefficient itself need not be continuous. So each summand is almost everywhere strongly measurable, its norm is bounded pointwise by the norm of that coefficient of `π`, and it is in `L²` by `MemLp.of_le_mul`. A finite sum of `L²` functions is in `L²`.

## Admissibility

Admissibility is the Library's `IsAdmissible π K` for a subgroup `K`: for every continuous matrix representation `τ : K →* Matrix (Fin d) (Fin d) ℂ`, the space `intertwiners π K d τ` of linear maps `T : ℂ^d → E` with `T (τ k *ᵥ x) = π k (T x)` is finite-dimensional.

`contragredientKronecker σ τ` is the representation `k ↦ σ(k⁻¹)ᵀ ⊗ τ(k)` of `K` on `ℂ^{ι × Fin d}`, the Kronecker product of the contragredient of `σ` with `τ`. `contragredientKroneckerFin σ τ e` is the same representation in the coordinates `Fin m`, transported along an enumeration `e : ι × Fin d ≃ Fin m` with `Matrix.reindexAlgEquiv`. The entries are continuous when `k ↦ σ(k⁻¹)` and `τ` are continuous. In particular, if `σ` is continuous and unitary, `σ(k⁻¹)` is the conjugate transpose of `σ k`.

`tensorIntertwinerEmbedding` restricts the contraction below to intertwiner spaces, and `tensorIntertwinerEmbedding_injective` proves its injectivity. `isAdmissible_matrixTensorAction_of_continuous_inv` uses this embedding to show that if `k ↦ σ(k⁻¹)` is continuous on `K` and `π` is admissible for `K`, then `σ ⊗ π` is admissible for `K`. This continuity holds for a continuous matrix action of a topological group. `isAdmissible_matrixTensorAction` gives the corresponding result for continuous unitary actions.

Let `τ` be a continuous matrix representation of `K` of dimension `d`, and let `e : ι × Fin d ≃ Fin m` be an enumeration. The linear map `tensorIntertwinerMap e` sends `T : ℂ^d → H` to `T' : ℂ^m → E` with `T' y = ∑ a, (T (j ↦ y (e (a, j))))_a`. In tensor notation, `T'` is the contraction of `T`, viewed as a map `ℂ^d → ℂ^ι ⊗ E`, with the pairing `(ℂ^ι)* ⊗ ℂ^ι → ℂ`. For `x ∈ ℂ^d` and an index `a`, the vector `y` supported on the indices `e (a, j)` with `y (e (a, j)) = x j` gives `T' y = (T x)_a`. This proves injectivity. If `T` intertwines `τ` and `σ ⊗ π`, writing the action of `σ(k⁻¹)ᵀ ⊗ τ(k)` in coordinates and using the intertwining property of `T` makes the matrix product `σ(k⁻¹) σ(k) = 1` contract the two copies of `σ`. The result is `π k (T' y)`, so `T'` intertwines `contragredientKroneckerFin σ τ e` and `π`. The intertwiner space of `σ ⊗ π` therefore embeds into a finite-dimensional intertwiner space of `π`.
