# Invariant inner products on quotients

This module shows that skew-Hermitian operators pass to quotients. Suppose a
finite-dimensional complex inner product space maps linearly onto `F`, and some
skew-Hermitian operators on it lie over operators on `F`. Then `F` carries an inner product
for which the operators below are skew-Hermitian. The declaration is in namespace
`Langlands.Archimedean.InvariantInnerProduct`.

## Statement

`exists_core_of_surjective`: let

- `N` be a finite-dimensional complex vector space with an inner product
  `c : InnerProductSpace.Core ℂ N`,
- `f : N →ₗ[ℂ] F` be a surjective linear map,
- `T_i` (`i : ι`) be endomorphisms of `N` and `U_i` endomorphisms of `F` with
  `f (T_i y) = U_i (f y)` for all `y`,
- each `T_i` be skew-Hermitian for `c`: `c(T_i y, z) + c(y, T_i z) = 0`.

Then there is an inner product `h : InnerProductSpace.Core ℂ F` with
`h(U_i u, w) + h(u, U_i w) = 0` for all `i`, `u`, `w`.

Inner products are `InnerProductSpace.Core` structures: positive definite Hermitian forms,
conjugate-linear in the first argument. The space `F` needs no topology. The index type `ι`
is arbitrary.

## Proof

Equip `N` with the normed and inner product space structures defined by `c`
(`InnerProductSpace.Core.toNormedAddCommGroup`, `InnerProductSpace.ofCore`). Let `K = ker f`.

- Each `T_i` preserves `K`, because `f (T_i y) = U_i (f y) = 0` for `y ∈ K`.
- Each `T_i` preserves the orthogonal complement `Kᗮ`: for `z ∈ Kᗮ` and `y ∈ K`,
  `⟨y, T_i z⟩ = -⟨T_i y, z⟩ = 0`.
- `K` is finite-dimensional, hence complete, so `K ⊓ Kᗮ = 0` and `K ⊔ Kᗮ = N`
  (`Submodule.inf_orthogonal_eq_bot`, `Submodule.sup_orthogonal_of_hasOrthogonalProjection`).
  Therefore `f` restricted to `Kᗮ` is a linear bijection `E : Kᗮ ≃ F`.

Define `h(u, w) = ⟨E⁻¹ u, E⁻¹ w⟩`. It is an inner product because `E⁻¹` is linear and
injective. Since `T_i` preserves `Kᗮ` and `f ∘ T_i = U_i ∘ f`, we get
`E⁻¹ (U_i u) = T_i (E⁻¹ u)`. So `h(U_i u, w) + h(u, U_i w)` equals
`⟨T_i E⁻¹u, E⁻¹w⟩ + ⟨E⁻¹u, T_i E⁻¹w⟩ = 0`.

This is the standard argument that an invariant inner product passes to quotients:
identify the quotient with the orthogonal complement of the kernel.
