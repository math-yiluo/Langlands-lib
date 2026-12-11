# The imaginary signature of a Weyl group element of an elliptic Cartan subalgebra

Let `𝔥` be an elliptic Cartan subalgebra with a positive system `P`, and let `n` lie in the
identity component of `⁰G` with `Ad(n) 𝔥 ⊆ 𝔥`. If `P' = n · P`, then
`ε_I(P, P') = det(Ad(n)|_𝔥)` by `ellipticCartanWeylSign_of_mem_connectedComponentOfOne`.
When `⁰G` is connected, this yields `ellipticCartanWeylSign`, which proves
`EllipticCartanWeylSignStatement R` for every `R`.

The proof computes determinants on `𝔤_ℂ`. It does not use the structure of the Weyl group as a
reflection group. Its inputs are the following:

* `Ad(n) 𝔥 ⊆ 𝔥`;
* membership of `n` in the identity component of `⁰G`;
* the θ-stability of `𝔥`;
* the one-dimensionality of root spaces (`finrank_cartanRootSpace_eq_one`).

The membership of `n` in the normalizer is not used.

Notation: `T = complexTraceForm` is the complexified trace form on `𝔤_ℂ`, and
`τ = complexDagger`. `Ad(n)` on `𝔤_ℂ` is `complexAdjoint n`. `𝔥_ℂ = complexCartan 𝔥` is the image
of `ℂ ⊗ 𝔥`. On functionals, `β ↦ n·β = β ∘ Ad(n)⁻¹` is `cartanRootTransport`.

## Step 1: `det Ad(n) = 1` on `𝔤_ℂ`

`Ad(g)` preserves `T` (`complexTraceForm_complexAdjoint`). `T` is nondegenerate because
`T(X, τ X) ≠ 0` for `X ≠ 0` (`eq_zero_of_complexTraceForm_complexDagger`). Hence
`det(Ad g)² = 1` (`det_complexAdjoint_mul_self`, using `det_mul_det_eq_one_of_pairing`). The
matrix entries of `Ad(g)` in a fixed basis are continuous in `g` (`continuous_apply_complexAdjoint`),
so `g ↦ det Ad(g)` is continuous (`continuous_det_complexAdjoint`). On the identity component of
`⁰G` it therefore takes the constant value `1`, its value at the identity
(`det_complexAdjoint_eq_one_of_mem_connectedComponentOfOne`, via
`IsPreconnected.eq_one_or_eq_neg_one_of_sq_eq`).

## Step 2: the decomposition `𝔤_ℂ = 𝔥_ℂ ⊕ N`

`signedRoot P : P × Bool → (𝔥 →ₗ[ℝ] ℂ)` sends `(α, true)` to `α` and `(α, false)` to `−α`. For a
positive system it is injective and its values are exactly the roots (`signedRoot_injective`,
`isCartanRoot_signedRoot`, `exists_signedRoot_eq`).

For each `α ∈ P`, choose a nonzero `e_α ∈ 𝔤_α`. Then `τ e_α ∈ 𝔤_{−α}` and `T(e_α, τ e_α) ≠ 0`
(`complexDagger_mem_neg_and_ne_zero`). Put `f_α = T(e_α, τ e_α)⁻¹ τ e_α`, so that
`T(e_α, f_α) = T(f_α, e_α) = 1`. The vectors `v(α, true) = e_α` and `v(α, false) = f_α` lie in the
independent root spaces `𝔤_{±α}`, so they are linearly independent (`iSupIndep_cartanRootSpace_comp`
of the module `ThetaStableCartanRootDecomposition`). Let `N` be their span. Each root space is a line, so
`N = Σ_α 𝔤_{±α}`. By the root space decomposition of `ThetaStableCartanRootDecomposition`, `𝔥_ℂ` and `N` are
complementary (`isCompl_complexCartan_span`). A map preserving two complementary subspaces has
determinant `det(f|_{𝔥_ℂ}) · det(f|_N)` (`det_eq_det_restrict_mul_det_restrict`, by conjugating
with `Submodule.prodEquivOfIsCompl` and using `LinearMap.det_prodMap`).

## Step 3: `𝔥_ℂ`

`Ad(n)` maps `𝔥_ℂ` into itself (`complexAdjoint_mem_complexCartan`). The map `ℂ ⊗ 𝔥 → 𝔤_ℂ` is
injective by flatness (`baseChange_subtype_injective`). Through it, `Ad(n)|_{𝔥_ℂ}` is the
complexification of `Ad(n)|_𝔥` (`complexAdjoint_baseChange_subtype`). By
`LinearMap.det_baseChange`, its determinant is `det(Ad(n)|_𝔥)`
(`det_complexAdjoint_restrict_complexCartan`).

## Step 4: `N`

`Ad(n)` maps `𝔤_β` into `𝔤_{n·β}` (`complexAdjoint_mem_cartanRootSpace_transport`), and `n·β` is a
root when `β` is (`isCartanRoot_transport_iff`). The lemma `exists_perm_signedRoot` gives a
permutation `π` of `P × Bool` with `signedRoot P (π i) = n · signedRoot P i`. Explicitly,
`π = (s × id) ∘ (flips)`:

* `s α ∈ P` is whichever of `±(n·α)` lies in `P`; the map `s` is injective, hence a permutation
  of `P`;
* the pair over `α` is flipped (`true ↔ false`) exactly when `n·α ∉ P`.

The factor `s × id` has sign `sign(s)² = 1`, so `sign π` is the product of the signs of the flips
(`sign_prodCongrLeft_mul_prodCongrRight`). That product is `(−1)^{#{α ∈ P : n·α ∉ P}}`, which is
`(−1)^{#(n·P \ P)}` via the bijection `α ↦ n·α`. Moreover `π` maps each pair
`{(α, true), (α, false)}` onto a pair `{(β, b), (β, !b)}`.

Since root spaces are lines, `Ad(n) v_i = c_i v_{π i}` for scalars `c_i`. Hence `Ad(n)` maps `N`
into itself. In the basis `v` of `N`, the matrix of `Ad(n)|_N` is monomial, and its determinant
is `sign π · ∏ c_i` (`det_restrict_span_of_apply_eq_smul`, with `det_monomial`). For each
`α ∈ P`, write `π(α, true) = (β, b)`. Then

`1 = T(v(α, true), v(α, false)) = T(Ad(n) v(α, true), Ad(n) v(α, false))`
`= c(α, true) c(α, false) T(v(β, b), v(β, !b)) = c(α, true) c(α, false)`.

So `∏ c_i = 1` (`prod_eq_one_of_pairing`), and `det(Ad(n)|_N) = (−1)^{#(n·P \ P)}`.

## Step 5: conclusion

Steps 1 to 4 give `1 = det(Ad(n)|_𝔥) · (−1)^{#(n·P \ P)}`, so
`det(Ad(n)|_𝔥) = (−1)^{#(n·P \ P)}` (`det_adjoint_restrict_eq_neg_one_pow`). By
`isConjugatePositiveSystem_iff_eq_image`, `P'` is the image of `P` under `cartanRootTransport`.
Every element of `P'` is a root, and the roots of an elliptic Cartan subalgebra are imaginary
(`IsEllipticCartan.isImaginaryCartanRoot`). So the filter in `imaginarySignature` keeps all of
`P' \ P`, and `ε_I(P, P') = (−1)^{#(P' \ P)} = det(Ad(n)|_𝔥)`.
