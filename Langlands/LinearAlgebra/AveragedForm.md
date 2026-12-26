# Averaged bilinear forms on the dual of a lattice

Let `X` be a free abelian group with a finite basis `b = (b_j)_{j ∈ J}`, let `W` be a finite group
acting on `X` through a homomorphism `ρ : W →* (X ≃ₗ[ℤ] X)`, and let `K` be a field. The module
constructs on the `K`-vector space `X →+ K` the form

`q(U, V) = ∑_{w ∈ W} ∑_{j ∈ J} U(ρ(w) b_j) · V(ρ(w) b_j)`,

the average over `W` of the standard form `∑_j U(b_j) V(b_j)` attached to the basis `b`. It is
symmetric, invariant under precomposition with every `ρ(g)`, and nondegenerate when `K` has
characteristic zero. This is the classical construction of a `W`-invariant inner product by
averaging over a finite group, written over an arbitrary field of characteristic zero. It is used
with `X` the character lattice of a split maximal torus and `W` the Weyl group of its root datum,
to produce a Weyl-invariant nondegenerate symmetric form on `Hom(X, K)`.

## Declarations

- `averagedForm b ρ K : LinearMap.BilinForm K (X →+ K)`: the form `q` above;
  `averagedForm_apply` states the defining formula.
- `averagedForm_isSymm`: `q` is symmetric.
- `averagedForm_invariant g U V`: `q (U ∘ ρ(g)) (V ∘ ρ(g)) = q U V`, where `U ∘ ρ(g)` is written
  `U.comp (ρ g).toLinearMap.toAddMonoidHom`.
- `coordEquiv b K : (X →+ K) ≃ₗ[K] (J → K)`: the coordinates `U ↦ (U(b_j))_j`, with inverse the
  extension `b.constr ℤ` of a family of values to a homomorphism.
- `dualBasis b K : Module.Basis J K (X →+ K)`: the basis dual to `b`; `dualBasis_apply` states
  `dualBasis b K k x = b.repr x k` (as an element of `K`), for `[DecidableEq J]`.
- `mat b ρ w : Matrix J J ℤ`: the integral matrix with entries `mat b ρ w j k = b.repr (ρ w (b j)) k`;
  `mat_one` states `mat b ρ 1 = 1`.
- `gram b ρ = ∑_w (mat b ρ w)ᵀ * mat b ρ w`.
- `toMatrix_averagedForm`: the matrix of `q` in `dualBasis b K` is the image of `gram b ρ` under
  `Int.castRingHom K`.
- `det_gram_ne_zero`: `(gram b ρ).det ≠ 0`.
- `averagedForm_nondegenerate`: for `[CharZero K]`, `q` is nondegenerate.

## Proofs

Bilinearity, symmetry and the formula are immediate from the definition. For invariance, the
left side equals `∑_w ∑_j U(ρ(g w) b_j) V(ρ(g w) b_j)` because `ρ` is multiplicative, and
reindexing the sum by the bijection `w ↦ g w` of `W` gives `q U V`.

The coordinate map is an isomorphism because a homomorphism `X → K` is determined by its values on
a basis and any family of values extends (`Module.Basis.ext`, `Module.Basis.constr_basis`). Its
inverse sends the `k`-th standard vector to the homomorphism `x ↦ b.repr x k`, which is checked by
comparing both `ℤ`-linear maps on the basis vectors. Hence the `(k, l)` entry of the matrix of `q`
in the dual basis is

`∑_w ∑_j b.repr (ρ w (b_j)) k · b.repr (ρ w (b_j)) l = ∑_w ((mat w)ᵀ * mat w) k l`,

which is the image in `K` of the `(k, l)` entry of `gram b ρ`.

If `det (gram b ρ) = 0`, there is a nonzero integral vector `v` with `gram b ρ *ᵥ v = 0`
(`Matrix.exists_mulVec_eq_zero_iff`, over the domain `ℤ`). Then

`0 = v ⬝ᵥ (gram b ρ *ᵥ v) = ∑_w (mat w *ᵥ v) ⬝ᵥ (mat w *ᵥ v)`,

using `(Aᵀ * A) *ᵥ v = Aᵀ *ᵥ (A *ᵥ v)` and `v ⬝ᵥ (Aᵀ *ᵥ u) = (A *ᵥ v) ⬝ᵥ u`. Each summand is a sum
of squares of integers, hence nonnegative, so every summand vanishes; the summand for `w = 1` is
`v ⬝ᵥ v` since `mat 1 = 1`, and `v ⬝ᵥ v = 0` forces `v = 0`, a contradiction.

Finally a bilinear form over a field is nondegenerate exactly when the determinant of its matrix in
some basis is nonzero (`LinearMap.BilinForm.nondegenerate_iff_det_ne_zero`). The determinant of the
matrix of `q` is the image in `K` of the nonzero integer `det (gram b ρ)`, which is nonzero when `K`
has characteristic zero.
