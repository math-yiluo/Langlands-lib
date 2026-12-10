# Fixed points of isometries and lower bounds for symmetric maps

This module proves two facts of linear algebra over a finite-dimensional real
vector space `E` carrying a positive definite symmetric bilinear form `B`. Both
proofs equip `E` with the inner product space structure given by `B` (the
private definition `positiveFormCore`) and then use Mathlib's Hilbert-space
results.

## `exists_fixed_mem_of_isometry`

Let `T : E →ₗ[ℝ] E` satisfy `B (T x) (T y) = B x y`, let `V` be a subspace,
and let

```
K = {x ∈ V | β i ≤ φ i x for every i}
```

for a family of linear functionals `φ i` and real numbers `β i`. If `K` is
nonempty and `T` maps `K` into itself, then `T` fixes a point of `K`.

The proof takes the point `v` of `K` nearest to `0`
(`exists_norm_eq_iInf_of_complete_convex`; `K` is convex and closed, hence
complete). The variational characterization
`norm_eq_iInf_iff_real_inner_le_zero`, applied to `T v ∈ K`, gives
`B v v ≤ B v (T v)`. Since `T` is an isometry,

```
B (T v - v) (T v - v) = 2 (B v v - B (T v) v) ≤ 0,
```

so `T v = v` by positivity.

## `exists_pos_mul_le_of_isSymmetric`

For a `B`-symmetric endomorphism `S` of `E` (`B (S x) y = B x (S y)`), there
is `c > 0` with `c B(b, b) ≤ B(S b, b)` for every `b` in the sum
`⨆ μ > 0, eigenspace S μ` of the eigenspaces of `S` for positive eigenvalues.

The proof takes the orthonormal eigenbasis `(e_i)` of `S` with eigenvalues
`λ_i` (`LinearMap.IsSymmetric.eigenvectorBasis`). For `b` in the sum of the
positive eigenspaces, `B (e_i) b = 0` whenever `λ_i ≤ 0`, since eigenvectors
for distinct eigenvalues of a symmetric map are orthogonal (checked on each
summand by `Submodule.iSup_induction`). Expanding in the basis,
`B b b = ∑ ⟨e_i, b⟩²` and `B (S b) b = ∑ λ_i ⟨e_i, b⟩²`, and `c` is the least
positive `λ_i` (or `1` if there is none).

## Use

In `ParabolicCompactLevi`, the first fact yields a point of the split part
`𝔞` of a parabolic pair that is fixed by the adjoint action of an element of
the maximal compact subgroup normalizing the parabolic; the second supplies the
positive constant that defines the cone in which that point is sought.

## Provenance

Both are standard facts: the first rests on the existence and the variational
characterization of the point of least norm in a closed convex set of a
Euclidean space, the second on the spectral theorem for a symmetric map. They are internal lemmas for the proof of the Langlands
decomposition (Knapp, *Representation Theory of Semisimple Groups* (1986),
§V.5, printed p. 133).
