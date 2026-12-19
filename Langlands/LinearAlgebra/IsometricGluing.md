# Isometric embeddings and gluing of positive definite forms

Module `Langlands.LinearAlgebra.IsometricGluing`, namespace `Langlands.LinearAlgebra`. It imports
only Mathlib (`Mathlib.Analysis.InnerProductSpace.PiL2`,
`Mathlib.LinearAlgebra.BilinearForm.Orthogonal`, `Mathlib.LinearAlgebra.QuadraticForm.Basic`).

The module proves elementary facts of Euclidean geometry. They allow one to place real
cocharacter spaces `ℝ ⊗ X_*(A)`, each carrying an invariant positive definite form, in one
Euclidean space so that the forms become the inner product and the spaces meet along a shared
subspace; this is the situation of the root arrangements of the centralizer descent
(`Langlands.Endoscopy.Weighted.CentralizerArrangement`), where the cocharacter space of the torus `A_M̃`
lies in both the cocharacter space of a split torus of `G` and that of a split torus of the
centralizer `D` (J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §4.3, pp. 142–143). The module contains only the linear algebra, which is standard;
no source is followed for it.

A "positive definite symmetric bilinear form" on a real vector space `V` is a
`B : LinearMap.BilinForm ℝ V` with `B.IsSymm` and `0 < B x x` for every `x ≠ 0`. The Euclidean
spaces are `EuclideanSpace ℝ (ULift.{w} (Fin n))`, the space `ℝⁿ` with its standard inner
product, indexed by `ULift (Fin n)` so that it lies in an arbitrary universe `w`.

## `exists_linearMap_euclidean_inner_eq`

For a finite-dimensional real vector space `V` (in universe `v`) and a positive definite
symmetric bilinear form `B` on `V`, there are `n : ℕ` and a linear map
`e : V →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin n))` with `⟪e x, e y⟫ = B x y` for all `x, y`.

Such an `e` is injective: this is `injective_of_inner_eq` below.

Proof. Mathlib's `LinearMap.BilinForm.exists_orthogonal_basis` gives a basis `b` of `V`, indexed
by `Fin (finrank ℝ V)`, that is orthogonal for `B`. Put `c i = √(B (b i) (b i))`, so
`c i * c i = B (b i) (b i)` because `B (b i) (b i) > 0`. The map `e` sends `x` to the vector
with coordinates `c i · (b.repr x) i` (read through `ULift`). Expanding `x` and `y` in the basis
and using orthogonality, `B x y = Σᵢ (b.repr x) i · (b.repr y) i · B (b i) (b i)`, which is the
sum `Σᵢ (c i · (b.repr x) i) (c i · (b.repr y) i)` computing `⟪e x, e y⟫`.

## `exists_euclidean_gluing`

Let `V₁` (universe `v₁`) and `V₂` (universe `v₂`) be finite-dimensional real vector spaces with
positive definite symmetric bilinear forms `B₁` and `B₂`, let `W` (universe `v₃`) be any real
vector space, and let `j₁ : W →ₗ[ℝ] V₁` and `j₂ : W →ₗ[ℝ] V₂` be linear maps with
`B₁ (j₁ a) (j₁ b) = B₂ (j₂ a) (j₂ b)` for all `a, b ∈ W`. Then there are `N : ℕ` and linear maps
`e₁ : V₁ →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N))` and
`e₂ : V₂ →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N))` such that

1. `⟪e₁ x, e₁ y⟫ = B₁ x y` for all `x, y ∈ V₁`;
2. `⟪e₂ x, e₂ y⟫ = B₂ x y` for all `x, y ∈ V₂`;
3. `e₁ ∘ₗ j₁ = e₂ ∘ₗ j₂`;
4. if `y ∈ V₂` satisfies `B₂ (j₂ a) y = 0` for all `a ∈ W`, then `⟪e₁ x, e₂ y⟫ = 0` for every
   `x ∈ V₁`.

So the two embeddings agree on `W`, and the `B₂`-orthogonal complement of `j₂ W` in `V₂` goes to
a subspace orthogonal to all of `e₁ V₁`. The maps `j₁`, `j₂`
need not be injective and `W` need not be finite-dimensional.

Proof. The kernel of `j₂` lies in that of `j₁`: if `j₂ a = 0` then
`B₁ (j₁ a) (j₁ a) = B₂ (j₂ a) (j₂ a) = 0`, so `j₁ a = 0`. Let `K = range j₂` and let `U` be the
`B₂`-orthogonal complement of `K` (`LinearMap.BilinForm.orthogonal B₂ K`). Positivity makes `K`
and `U` disjoint, so `B₂` restricted to `K` is nondegenerate and `V₂ = K ⊕ U`
(`LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate`); write `p : V₂ → K` and
`q : V₂ → U` for the two projections (`Submodule.projectionOnto`). Through the isomorphism
`W ⧸ ker j₂ ≃ K` and the inclusion of kernels, `j₁` descends to a linear map `φ : K → V₁` with
`φ (j₂ a) = j₁ a`, so `B₁ (φ k) (φ k') = B₂ k k'` on `K`.

On `V₁ × U` the form `B₀ ((x, u), (x', u')) = B₁ x x' + B₂ u u'` is symmetric and positive
definite, and `exists_linearMap_euclidean_inner_eq` gives `e : V₁ × U → ℝᴺ` with
`⟪e z, e z'⟫ = B₀ z z'`. Put `e₁ x = e (x, 0)` and `e₂ v = e (φ (p v), q v)`. Then (1) is
immediate. For (2), `⟪e₂ x, e₂ y⟫ = B₂ (p x) (p y) + B₂ (q x) (q y)`, and this is `B₂ x y` because
`x = p x + q x`, `y = p y + q y` and the cross terms vanish (`q y ∈ U` is orthogonal to `p x ∈ K`,
and `B₂` is symmetric). For (3), `p (j₂ a) = j₂ a` and `q (j₂ a) = 0`, so
`e₂ (j₂ a) = e (j₁ a, 0) = e₁ (j₁ a)`. For (4), the hypothesis says `y ∈ U`, so `p y = 0` and
`⟪e₁ x, e₂ y⟫ = B₁ x 0 + B₂ 0 y = 0`.

## `injective_of_inner_eq`

If `B` is a bilinear form on a real vector space `V` with `0 < B x x` for every `x ≠ 0`, and
`e : V →ₗ[ℝ] E` is a linear map to a real inner product space `E` with `⟪e x, e y⟫ = B x y` for
all `x, y`, then `e` is injective. Proof: if `e x = 0` and `x ≠ 0`, then
`0 < B x x = ⟪e x, e x⟫ = 0`.

## `exists_isometric_gluing`

The form of `exists_euclidean_gluing` used for the root arrangements, with injectivity recorded
and without conclusion (4). Let `S`, `V`, `V'` be real vector spaces (in arbitrary universes),
`V` and `V'` finite-dimensional with positive definite symmetric bilinear forms `β` and `β'`, and
let `φ : S →ₗ[ℝ] V` and `φ' : S →ₗ[ℝ] V'` be linear maps with
`β (φ s) (φ t) = β' (φ' s) (φ' t)` for all `s, t ∈ S`. Then there are `N : ℕ` and linear maps
`emb : V →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N))` and
`emb' : V' →ₗ[ℝ] EuclideanSpace ℝ (ULift.{w} (Fin N))`, in this order of conclusions:
`emb` is injective, `emb'` is injective, `⟪emb x, emb y⟫ = β x y`, `⟪emb' x, emb' y⟫ = β' x y`,
and `emb ∘ₗ φ = emb' ∘ₗ φ'`. The universe `w` is the first universe parameter of the theorem.

Proof: `exists_euclidean_gluing` with `V₁ = V`, `V₂ = V'`, `W = S`, `j₁ = φ`, `j₂ = φ'` gives the
maps and the last three conclusions; `injective_of_inner_eq` gives the first two.
