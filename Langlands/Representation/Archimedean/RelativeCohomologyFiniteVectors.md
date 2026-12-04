# Relative cohomology with coefficients in finite vectors

This module compares relative cohomology `H^q(𝔤, K; V' ⊗ W)` and `H^q(𝔤, K; V ⊗ W)` for a
Harish-Chandra pair `P` (`HarishChandraPair`), when `V'` maps injectively onto a subspace of
`V` that contains every `K`-finite vector. The Lie algebra `L` and the coefficient module `W`
are finite-dimensional. This is the passage from smooth vectors to `K`-finite vectors in
Borel–Wallach, *Continuous cohomology, discrete subgroups, and representations of reductive
groups* (2nd ed., 2000), I.2.2 and I.5.1. A relative cochain is determined by its values on
the finite-dimensional `Λ^q(𝔤/𝔨)` and is `K`-equivariant, so all its values are `K`-finite.

## Declarations

- `restrictLieAction π S hS` restricts a Lie algebra action `π` on `V` to a subspace `S`
  that every `π X` preserves. `restrictLieAction_apply` gives its values.
- `tensorCoefficientIntertwiners σK σ f` is `f ⊗ id_W`, the tensor product of a coefficient
  intertwiner `f : V' → V` with the identity of `W`. It intertwines `ρ'.tprod σK` with
  `ρ.tprod σK`, and `lieTensorRepresentation π' σ` with `lieTensorRepresentation π σ`.
- `chevalleyEilenbergDifferential_compAlternatingMap` states that postcomposition with a
  coefficient intertwiner commutes with the Chevalley–Eilenberg differential.
  `compAlternatingMap_mem_cochains` states that this postcomposition preserves cochains.
  Conversely, `mem_cochains_of_compAlternatingMap` states that `z` is a cochain when `f ∘ z`
  is one and `f` is injective.
- `cohomologyMap_mk` computes `HarishChandraPair.cohomologyMap` on the class of a cocycle.
- `finite_span_range_alternatingMap`: the values of an alternating map on a
  finite-dimensional space span a finite-dimensional subspace. The map is expanded in a
  basis by multilinearity.
- `isFiniteVector_of_mem_equivariantCochains`: every value `c(x)` of a `K`-equivariant
  alternating map is `K`-finite. Indeed `ρ(k) c(x) = c(Ad(k) x)`, so the orbit of `c(x)`
  lies in the span of the values of `c`.
- `mem_range_rTensor_of_isFiniteVector`: let `W` be finite-dimensional and let `u` be a
  finite vector of `V ⊗ W` for `ρ ⊗ σK`. Then `u` lies in the image of `ι ⊗ id_W` for every
  linear map `ι` whose image contains the finite vectors of `V`. In the proof, `b_j` is a
  basis of `W` with coordinate functions `b_j^*`. Write `u = ∑_j c_j(u) ⊗ b_j`, where `c_j`
  is contraction with `b_j^*`. The vectors `(ρ(k) ⊗ 1) u = (1 ⊗ σK(k)⁻¹)(ρ(k) ⊗ σK(k)) u`
  lie in the image of `End(W) ⊗ span(orbit of u)` under `(T, y) ↦ (1 ⊗ T) y`, which is
  finite-dimensional. Each `c_j` turns `ρ(k) ⊗ 1` into `ρ(k)`. So the orbit of `c_j(u)` lies
  in a finite-dimensional space, and `c_j(u)` is a finite vector of `V`.
- `injective_tensorCoefficientIntertwiners`: `ι ⊗ id_W` is injective when `ι` is, since
  `W` is flat over `ℂ`.
- `exists_cochain_factor`: let `ι` be an injective intertwiner whose image contains the
  finite vectors. Then every cochain with coefficients in `V ⊗ W` is `(ι ⊗ id) ∘ c'` for a
  cochain `c'` with coefficients in `V' ⊗ W`.
- `cohomologyMap_tensor_bijective` and `cohomologyTensorEquivOfFiniteVectors` state that,
  under the same hypotheses, `ι ⊗ id_W` induces a bijection
  `H^q(𝔤, K; V' ⊗ W) → H^q(𝔤, K; V ⊗ W)`. Cocycles and coboundaries both factor
  through `ι ⊗ id_W`, and this map is injective because `W` is flat over `ℂ`.

The Lie action on an invariant submodule is `BGChase.restrictLie`. [Restricted Lie actions](BGChaseReps.md)

`compAlternatingMap_mem_cocycles` gives the corresponding cocycle after postcomposition with a coefficient intertwiner.
