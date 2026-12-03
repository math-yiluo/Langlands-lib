# An isolating element of the algebraic level Hecke algebra

Let `k` be a field of characteristic zero, `G` a topological group, `K` a compact open level
and `H = LevelHeckeAlgebra k K.subgroup`. For a field `M` over `k`, write `H_M` for the
Hecke algebra over `M` and `c_M : H → H_M` for `changeCoefficientRing` along `k → M`.

## `IsolatingLevelHeckeElementStatement`

The hypotheses:

- `π` is an admissible representation of `G` over `k`;
- `π ⊗_k k̄` is irreducible;
- `π^K ≠ 0`;
- `B i` (`i` in a finite type) are finite-dimensional `k`-vector spaces with a semisimple
  `H`-module structure compatible with `k`.

Then there is `h ∈ H` with `tr_k(h | π^K) = 1` such that, for every field `M` over `k`, every
`i` and every `H_M`-module `N` with an `M`-linear isomorphism `e : M ⊗_k B i ≃ N` carrying the
extension of each `a ∈ H` to `c_M(a)`:

1. `Hom_{H_M}((π ⊗_k M)^K, N)` is finite-dimensional over `M`. For every `H_M`-linear
   `γ : N → N`, `tr_M(c_M(h) ∘ γ | N) = tr_M(f ↦ γ ∘ f | Hom_{H_M}((π ⊗_k M)^K, N))`.
2. `c_M(h)` acts by zero on every simple `H_M`-module `S` that has a nonzero `H_M`-linear map
   to `N` and is not isomorphic to `(π ⊗_k M)^K`.

## Proof of `isolatingLevelHeckeElement`

Write `P = π^K`. Admissibility makes `P` finite-dimensional.
`surjective_hecke_action_of_absolute` shows that `H` maps onto `End_k(P)`. Choose
`u ∈ P` nonzero and a linear form `ℓ` with `ℓ(u) = 1`. The full image gives `a • w = x` for
any `w ≠ 0` and any `x` (`exists_smul_eq_of_surjective`), so `P` is a simple `H`-module.

`Q = P × Π_i B i` is a finite-dimensional semisimple `H`-module. Mathlib has no instance for
products of two semisimple modules, so `isSemisimpleModule_prod` proves it from the ranges
of the two inclusions. `cyclicLift` applied to the inclusion of `P` gives a lift
`σ₀ : P → H` of `u` that is linear modulo the annihilator of `Q`. Let `a₀ ∈ H` act on `P` as
`y ↦ ℓ(y) u`, and put `σ(x) = σ₀(x) a₀` (`exists_normalized_lift`). This `σ` is still a
lift of `u` modulo the annihilator of `Q`. Moreover `h = σ(u)` acts on `P` as
`y ↦ ℓ(y) u`, so `tr(h | P) = ℓ(u) = 1` by `LinearMap.trace_smulRight`.

For a field `M` over `k`, `fixedVectorsBaseChangeEquiv` identifies `M ⊗_k P` with
`(π ⊗_k M)^K` compatibly with Hecke operators. The `M`-linear extension
`σ_M(m ⊗ x) = m • c_M(σ(x))` (`LinearMap.liftBaseChange`, for the `k`-module structure on
`H_M` through `M`) is a lift of `u_M = 1 ⊗ u`. The element `c_M(h) = σ_M(u_M)`. Every
element of `H` killing `B i` has image in `H_M` killing `N`, through `e`. The images of `H`
span `H_M` (`span_range_changeCoefficientRing`). By induction on pure tensors and on the
span, `σ_M` is therefore equivariant on `N`. Assertion 1 is then `cyclicLiftTrace`.

For assertion 2, a nonzero map from a simple module is injective, so equivariance passes to
`S` (`lift_equivariant_of_injective`). `(π ⊗_k M)^K` is simple by
`isSimpleModule_fixedVectors`. Here `π ⊗_k M` is irreducible by
`isIrreducible_baseChange_of_absolute`, has nonzero `K`-fixed vectors by
`fixedVectors_baseChange_ne_bot_iff`, and `M` has characteristic zero. Then
`lift_smul_eq_zero` applies.

## Models after a further extension of scalars

`heckeModelBaseChange` (`HeckeModelBaseChangeStatement`) concerns fields `k → L → M` and a
smooth representation `ρ` over `L`. A Hecke-compatible model `L ⊗_k B ≃ ρ^K` gives a
Hecke-compatible model `M ⊗_k B ≃ (ρ ⊗_L M)^K`. The model is the composite of
`TensorProduct.AlgebraTensorModule.cancelBaseChange`, the base change of the given model and
`fixedVectorsBaseChangeEquiv`. Compatibility is checked on pure tensors, using
`fixedVectorsBaseChangeEquiv_hecke` and `changeCoefficientRing_changeCoefficientRing`
(coefficient change along `k → L` and then along `L → M` is change along `k → M`).

`heckeModelExtendScalars` (`HeckeModelExtendScalarsStatement`) is the same statement for a
smooth representation with a commuting action of a group `Γ`. The extended fixed vectors are
written through `ScalarExtensionFixedVectors.extendScalarsActionFunctor`.
`isScalarTower_fixedVectors_extendScalars` records the compatibility of the two scalar
actions on those fixed vectors.

## Origin

Kottwitz (*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §1, printed p. 655) chooses a Hecke function acting by a nonzero
scalar on the selected constituent, normalized to trace one, and by zero on the other
constituents. The element constructed here acts on `π^K` by the rank-one map `ℓ(-) u` of
trace one. This choice is internal to the Library. It is a derived input: the full Hecke
image on `π^K` allows any trace-one endomorphism there. The simplicity of nonzero fixed
vectors, used here through `Langlands.Shimura.LevelHeckeIrreducible`, is the fixed-level
implication of David Renard, *Représentations des groupes réductifs p-adiques*, French
version dated 9 July 2026, III.1.5, Theorem (i), printed pp. 60–61. The determination of an
irreducible representation by its nonzero fixed-vector Hecke module, recorded in the same
module, is Theorem (ii) there.
