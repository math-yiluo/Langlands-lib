# Norm-one units of an étale algebra with involution

This module extends `Langlands.BaseChange.QuadraticFactorNorm` from a field with involution to a
finite reduced commutative algebra with involution, factor by factor: a unit of norm one for the
involution is a norm, along a cyclic algebra, of a unit of norm one. Statements of this kind
enter the comparison of norms for unramified unitary groups (cf. Labesse, *Cohomologie,
stabilisation et changement de base*, Astérisque 257 (1999), pp. 61–62).

- `residueTensorEquiv A L`: for a reduced Artinian commutative `F`-algebra `A` with finitely many
  maximal ideals (`IsArtinianRing.equivPi`), the `F`-algebra isomorphism
  `A ⊗_F L ≃ ∏_I (A/I) ⊗_F L` over the maximal ideals `I` of `A`. It is assembled from
  `IsArtinianRing.equivPi`, the commutativity of the tensor product and
  `Algebra.TensorProduct.piRight`. `residueTensorEquiv_tmul` computes it on pure tensors:
  `a ⊗ l ↦ (a mod I ⊗ l)_I`.
- `tensorFactorAut_fixed_mem_range`: for a commutative `F`-algebra `A` and a cyclic `F`-algebra
  `L` (`IsCyclicAlgebra σ l`), every element of `A ⊗_F L` fixed by `1 ⊗ σ` lies in the image of
  `A`. The fixed elements of `σ` on `L` are `F`, so `F → L → L` (the second map `σ - 1`) is
  exact; tensoring with the flat `F`-module `A` keeps it exact. The argument is that of the
  private fixed-point lemma of `Langlands.BaseChange.CyclicAlgebraBaseChange`, where `A` is a
  field.
- `exists_unitary_norm_eq_of_etale`: let `F` be a characteristic-zero nonarchimedean local field,
  `A` a finite reduced commutative `F`-algebra and `τ` an involutive `F`-algebra automorphism of
  `A` that maps every maximal ideal into itself. Let `E/F` be a finite abelian Galois extension
  with an `F`-algebra map `ι : E → A` and an element `e₀ ∈ E` such that `τ(ι e₀) - ι e₀` is a
  unit of `A`, so that `τ` acts nontrivially on every residue field `A/I`. Let
  `v : Fˣ → ℤ` be an additive map such that `x` is a norm from `E` exactly when `v(x)` is even.
  Let `L` be a cyclic `F`-algebra (`IsCyclicAlgebra σ l`) from which every `x` with `v(x) = 0` is
  a norm. Then for every `γ ∈ Aˣ` with `γ · τ(γ) = 1` there is a unit `u` of `A ⊗_F L` with
  `u · (τ ⊗ 1)(u) = 1` and `∏_{k < l} (1 ⊗ σ)^k(u) = γ ⊗ 1`.

## Proof

On each residue field `A/I`, `τ` induces an involution (`Ideal.quotientEquivAlg`), and the image
of `γ` has norm one for it. The field case, `exists_unitary_norm_eq` of
`Langlands.BaseChange.QuadraticFactorNorm`, gives a unit `u_I` of `(A/I) ⊗_F L` with
`u_I · (τ ⊗ 1)(u_I) = 1` whose norm to `A/I` is the image of `γ`. Since `(A/I) ⊗_F L` is a
cyclic `A/I`-algebra (`IsCyclicAlgebra.scalarExtension`), this norm is the product of the
conjugates of `u_I` under `1 ⊗ σ` (`IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`). The unit
`u` is the preimage of `(u_I)_I` under `residueTensorEquiv`; this isomorphism intertwines
`τ ⊗ 1` and `1 ⊗ σ` with their factorwise counterparts (checked on pure tensors), so both
identities follow from the factorwise ones.
- `exists_mul_eq_tmul_of_etale`: under the hypotheses of `exists_unitary_norm_eq_of_etale`, let
  `γ ∈ A` with `γ · τ(γ) = ν ∈ Fˣ`, and let `x₁` be a unit of `A ⊗_F L` with
  `x₁ · (τ ⊗ 1)(x₁) = 1 ⊗ c` for a unit `c` of `L` with `N_{L/F}(c) = ν`. Then some unit `x` has
  `x · (τ ⊗ 1)(x) = 1 ⊗ c` and `∏_{k < l} (1 ⊗ σ)^k(x) = γ`. The product `a` of the conjugates
  of `x₁` is fixed by `1 ⊗ σ` (because `σ^l = 1`), so `a` comes from some `a₁ ∈ A`
  (`tensorFactorAut_fixed_mem_range`). Since `τ ⊗ 1` commutes with `1 ⊗ σ`,
  `a₁ · τ(a₁)` maps to the product of the conjugates of `1 ⊗ c`, which is
  `1 ⊗ N_{L/F}(c) = ν` (`IsCyclicAlgebra.prod_powers_eq_algebraMap_norm`). The map `A → A ⊗_F L`
  is injective (`Algebra.TensorProduct.includeLeft_injective`), so `a₁ · τ(a₁) = ν`. Hence `γ`
  and `a₁` are units and `γ' = γ a₁⁻¹` satisfies `γ' · τ(γ') = 1`; the previous theorem gives `u`
  for `γ'`, and `x = x₁ u` works.
