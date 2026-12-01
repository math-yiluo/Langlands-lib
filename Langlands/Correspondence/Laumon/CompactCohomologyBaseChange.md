# Compactly supported cohomology under a finite extension of the base field

Module `Langlands.Correspondence.Laumon.CompactCohomologyBaseChange`.

Let `k ⊂ k₁` be finite fields (`Algebra k k₁`), `ℓ` a prime different from their characteristic
and `Λ = Profinite.padicAlgClRingObj ℓ`. For a scheme `X` over `k` (an object of
`Over (Spec k)`, locally of finite type, quasi-compact and separated) and a bounded constructible
complex `K` on `X`, the module `EulerPoincare` defines

- `compactCohomologyDimension k ℓ X K n = dim_E H^n_c(X ⊗ k̄, K)`, the dimension over
  `E = PadicAlgCl ℓ` of the `n`-th compactly supported cohomology of the Weil realization
  `weilRealization k ℓ X K`;
- `compactEulerCharacteristic k ℓ X K = Σ_n (-1)^n dim_E H^n_c(X ⊗ k̄, K)`.

## Main results

**`compactCohomologyDimension_schemeUpperStar`.** Let `X₁` be a scheme over `k₁` with the same
finiteness hypotheses and `g : X₁ ⟶ X` a morphism of schemes such that

```
X₁ ──g──▶ X
│         │
▼         ▼
Spec k₁ ─▶ Spec k
```

is a pullback square (the hypothesis
`IsPullback g X₁.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k k₁)))`); the typical
case is the projection `X ⊗_k k₁ ⟶ X`. Then for every bounded constructible complex `K` on `X`
and every `n`,

`compactCohomologyDimension k₁ ℓ X₁ (g^*K) n = compactCohomologyDimension k ℓ X K n`,

with `g^*K = (schemeUpperStar ℓ g).obj K`. In words: `dim H^n_c(X₁ ⊗ k̄₁, g^*K) =
dim H^n_c(X ⊗ k̄, K)`. Geometrically, `X₁ ⊗_{k₁} k̄₁` is `X ⊗_k k̄` once an algebraic closure of
`k₁` is identified with one of `k` over `k`, and `g^*K` restricts to the pullback of `K`.

**`compactEulerCharacteristic_schemeUpperStar`.** Consequently
`compactEulerCharacteristic k₁ ℓ X₁ (g^*K) = compactEulerCharacteristic k ℓ X K`.

## Auxiliary results

- `finrank_compactlySupportedCohomology_spec`: for a finite field `k₀` and a Weil complex `K` on
  the point `Spec k₀` (over itself through the identity), `dim H^n_c(K)` equals the dimension of
  the stalk `(𝓗ⁿK)_z` at the closed point `z`. The direct image with compact support along the
  identity is the identity (weil-conjectures' `WeilComplex.derivedLowerShriekIdObjIso`), so
  `H^n_c(K)` is the global sections of `𝓗ⁿK` on the geometric fibre
  (`WeilSheaf.globalSectionsEquivOfIso`). The geometric point `s` over `z` used to define stalks
  (`geometricFiberPointOfFinitePoint`) is an isomorphism `Spec k̄₀ ≅ (Spec k₀) ⊗ k̄₀`: its
  composite with the projection to `Spec k̄₀` is the identity
  (`geometricFiberPointOfFinitePoint_comp_geometricFiberToAlgebraicClosure`), and that projection
  is an isomorphism, being the base change of the identity. Hence restriction of global sections
  to the stalk at `s` (`WeilSheaf.globalSectionsToStalkObj`) is an isomorphism.
- `compactCohomologyDimension_fourierBase`: the same statement for the point
  `fourierBase k = Spec k` (an object of `Over (Spec k)` through the identity), in the notation of
  `compactCohomologyDimension` and `stalkDimension`:
  `compactCohomologyDimension k ℓ (fourierBase k) M n = stalkDimension k ℓ (fourierBase k) M n z`.

## Proof of `compactCohomologyDimension_schemeUpperStar`

Let `a : X ⟶ fourierBase k` and `a₁ : X₁ ⟶ fourierBase k₁` be the structure morphisms (as
morphisms of `Over (Spec k)` and `Over (Spec k₁)`) and `c : Spec k₁ ⟶ Spec k`. Write `z` and `z₁`
for the closed points of `Spec k` and `Spec k₁` (`closedPoint_mem_finitePoints`). The proof is a
chain of equalities.

1. `dim H^n_c(X₁, g^*K) = dim H^n_c(Spec k₁, a₁_!(g^*K))` over `k₁`
   (`compactCohomologyDimension_lowerShriek`); here `a₁_!` is `boundedConstructibleLowerShriek`,
   attached to the compactification of `a₁` chosen by Nagata's theorem over `k₁`.
2. This is the stalk dimension of `a₁_!(g^*K)` at `z₁` over `k₁`
   (`compactCohomologyDimension_fourierBase`).
3. Regard `X₁` and `Spec k₁` as schemes over `k` (`restrictBase`). The stalk dimension at `z₁`
   is the same over `k` (`stalkDimension_restrictBase`). Over `k`, the lower shriek along `a₁`
   attached to the same compactification (`boundedConstructibleLowerShriekOfCompactification`)
   is the same functor as `a₁_!` over `k₁`: both are built from the underlying morphisms of
   schemes of the compactification, and Lean identifies them by unfolding the definitions. Also
   `g^*K` is the pullback `boundedConstructibleUpperStar` along `g` regarded as a morphism over
   `k`.
4. The square above, read in `Over (Spec k)` with `X₁` and `Spec k₁` regarded over `k`, is a
   pullback square (`IsPullback.of_map` along `Over.forget`). Proper base change
   (`compactSupportBaseChangeIso`, module `FourierPullback`) gives
   `c^*(a_!K) ≅ a₁_!(g^*K)`, so their stalk dimensions at `z₁` agree (`stalkDimension_congr`).
5. The stalk dimension of `c^*(a_!K)` at `z₁` over `k` is that of `a_!K` at `z = c(z₁)`
   (`stalkDimension_upperStar`).
6. This is `dim H^n_c(Spec k, a_!K)` (`compactCohomologyDimension_fourierBase`), which is
   `dim H^n_c(X, K)` (`compactCohomologyDimension_lowerShriek`).

The Euler characteristic statement follows by `finsum_congr`.
