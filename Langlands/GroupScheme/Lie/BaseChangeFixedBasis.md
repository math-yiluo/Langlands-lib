# A Galois-fixed basis of the Lie algebra after a change of base field

Module `Langlands.GroupScheme.Lie.BaseChangeFixedBasis`, namespace `Langlands.GroupScheme.Lie`.

Let `k` and `K` be fields in one universe `u` with an algebra `k → K`, and let `G` be a group
scheme over `Spec k` with affine structure morphism that is locally of finite type
(`LocallyOfFiniteType G.X.hom`). Write `G_K` for its base change along
`algebraBaseMap k K`. The Lie algebra of `G_K` over `K` is the dual-number identity kernel
`Additive (lieKernel G_K K)`, and every `σ : K ≃ₐ[k] K` acts on it by the semilinear map
`baseChangeGaloisEquiv k K G σ` of module `Langlands.GroupScheme.Lie.WeightSupportGalois`
(the coefficient map of `σ` on the Lie algebra of `G` with coefficients in `K`, transported
through `kernelBaseChangeLinearEquiv`). No finiteness, separability or normality of `K / k`
is assumed anywhere in the module.

## Contents

- `baseChangeFixedBasis k K G`: a `K`-basis of `Additive (lieKernel G_K K)`, indexed by
  `Module.Free.ChooseBasisIndex k (Additive (lieKernel G k))`. It is the basis
  `kernelBaseChangeBasis G K e` of module `Langlands.GroupScheme.Lie.KernelBaseChangeSpan`,
  for the chosen `k`-basis `e = Module.Free.chooseBasis k (Additive (lieKernel G k))`,
  transported through the inverse of `kernelBaseChangeLinearEquiv k K G K`. Its vectors are
  the changed vectors `lieKernelMapLinear G (Algebra.ofId k K) (e i)`, read in the Lie algebra
  of `G_K`.
- `baseChangeGaloisEquiv_baseChangeFixedBasis`: `baseChangeGaloisEquiv k K G σ` fixes every
  vector of `baseChangeFixedBasis k K G`.
- `baseChangeFixedBasis_repr_baseChangeGaloisEquiv`: the `i`-th coordinate of
  `baseChangeGaloisEquiv k K G σ x` is `σ` applied to the `i`-th coordinate of `x`.
- `exists_ne_zero_baseChangeGaloisEquiv_eq_of_finrank_eq_one`: let `W` be a `K`-submodule
  of `Additive (lieKernel G_K K)` with `Module.finrank K W = 1`, and `S` a set of
  automorphisms `σ : K ≃ₐ[k] K` whose maps `baseChangeGaloisEquiv k K G σ` send `W` into `W`.
  Then `W` contains a nonzero vector `x` with `baseChangeGaloisEquiv k K G σ x = x` for every
  `σ ∈ S`.

## Proofs

- Fixed basis vectors: `baseChangeGaloisEquiv_apply` reduces the claim to the coefficient
  maps on the Lie algebra of `G`. By `kernelCoefficientMap_comp`, applying the coefficient map
  of `σ` after that of `Algebra.ofId k K` is the coefficient map of
  `σ.toAlgHom.comp (Algebra.ofId k K)`, which equals `Algebra.ofId k K` because there is only
  one `k`-algebra map `k → K`.
- Coordinates: write `x` as the finite linear combination of the basis with its coordinates
  (`Module.Basis.linearCombination_repr`). The map `baseChangeGaloisEquiv k K G σ` is additive
  and `σ`-semilinear and fixes the basis vectors, so it sends this combination to the
  combination with coordinates transformed by `σ` (`Finsupp.mapRange`); its coordinates are
  read off by `Module.Basis.repr_linearCombination`.
- Fixed vector in a stable line: choose a nonzero `w ∈ W` and a basis index `i` at which its
  coordinate is nonzero, and put `x = (B.repr w i)⁻¹ • w`, whose `i`-th coordinate is `1`.
  For `σ ∈ S` the vector `baseChangeGaloisEquiv k K G σ x` lies in the line `W`, hence equals
  `c • x` for some `c ∈ K` (`exists_smul_eq_of_finrank_eq_one`). Comparing `i`-th coordinates
  gives `c = c * 1 = σ 1 = 1`, so `x` is fixed.

## Mathematical origin

This is the elementary form of Galois descent for a line: a `K`-line in `K ⊗_k V` that is
stable under a group of automorphisms acting on the first factor is spanned by a vector with a
coordinate equal to `1`, and such a vector is invariant. The Library's isomorphism
`kernelScalarExtension G A : A ⊗[k] Additive (lieKernel G k) ≃ Additive (lieKernel G A)` of
module `Langlands.GroupScheme.Lie.ScalarExtension`, through `kernelBaseChangeBasis`, supplies
the `k`-structure of the Lie algebra; it is the reason for the hypothesis that `G` is locally
of finite type. Unlike the Hilbert 90 argument of `RelativeRoot.exists_fixedWeight_equivariant_coordinates`
(module `Langlands.GroupScheme.Lie.WeightLineGaloisCoordinates`), which assumes
`FiniteDimensional k L`, this argument applies to every field extension, in particular to an
algebraic closure.
