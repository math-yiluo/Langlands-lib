# Splitting the semilocal block-swap integral over disjoint sets of places

Throughout, `F` is a number field, `Mat` is the additive group of adelic
`(t + 1) × (r + 1)` matrices with its Borel σ-algebra, and for a finite place `v`,
`LocalMat v` is the group of `(t + 1) × (r + 1)` matrices over the completion `F_v` with the
additive Haar measure `localBlockSwapMeasure r t v` normalized by giving the integral matrices
volume one. For a finite set `S` of finite places, `localMatricesHom r t S` sends a family
`X : Π v : S, LocalMat v` to `∑ v : S, localMatrix v (X v)`, the adelic matrix with component
`X v` at each `v ∈ S` and `0` elsewhere (module `GeneralLinearResidualBlockSwapSemilocalFubini`).
For a function `φ` on `GL_N(𝔸_F)` (`N = r + t + 2`), `s ∈ ℂ`, `g ∈ GL_N(𝔸_F)` and `Z ∈ Mat`,
`blockSwapSemilocalIntegral r t S φ s g Z` is the integral of the ordinary block-swap twisted
kernel `blockSwapTwistedKernel φ s g` at `localMatricesHom r t S X + Z` over the families `X`
at `S` for the product measure `Measure.pi (fun v : S => localBlockSwapMeasure r t v)`
(module `GeneralLinearResidualBlockSwapSemilocalIntegral`).

This module proves that the semilocal integral factors as an iterated integral over any
splitting of `S` into disjoint parts, in particular one place at a time. It is the measure
theoretic step of writing the block-swap intertwining integral at the places of `S` as an
iterated integral of local integrals, one place after another; it says nothing about
factorization of `φ` itself.

The statements take an instance `[DecidableEq (FinitePlace F)]`, which forms `S ∪ S'` and
`insert v S`; any instance may be used.

## Gluing families on a disjoint union

`localMatricesHom_piFinsetUnion h X X'`: for disjoint `S` and `S'` (`h : Disjoint S S'`),
families `X` at `S` and `X'` at `S'`, and the glued family
`Equiv.piFinsetUnion _ h (X, X')` at `S ∪ S'` (Mathlib's equivalence between pairs of families
on `S` and `S'` and families on `S ∪ S'`),

```
localMatricesHom r t (S ∪ S') (Equiv.piFinsetUnion _ h (X, X'))
  = localMatricesHom r t S X + localMatricesHom r t S' X'.
```

Proof: the sum over `S ∪ S'` is reindexed along `Equiv.Finset.union S S' h : S ⊕ S' ≃ S ∪ S'`
and split into the sums over the two summands (`Fintype.sum_sum_type`); on `S` the glued family
is `X` (`Equiv.piFinsetUnion_left`) and on `S'` it is `X'` (`Equiv.piFinsetUnion_right`).

## Fubini over a disjoint union

`integral_localMatricesHom_union h hf`: let `f : Mat → ℂ`, `Z ∈ Mat`, and assume
`X ↦ f (localMatricesHom r t (S ∪ S') X + Z)` is integrable for the product of the local
measures at the places of `S ∪ S'`. Then

1. for almost every family `X` at `S`, the function
   `X' ↦ f (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z))` is integrable for the
   product measure at `S'`;
2. its integral is an integrable function of `X` for the product measure at `S`;
3. ```
   ∫ X, f (localMatricesHom r t (S ∪ S') X + Z) ∂(product at S ∪ S')
     = ∫ X, ∫ X', f (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z))
         ∂(product at S') ∂(product at S).
   ```

Proof: Mathlib's `measurePreserving_piFinsetUnion` says that the gluing map
`MeasurableEquiv.piFinsetUnion` carries the product of the product measures at `S` and at `S'`
to the product measure at `S ∪ S'`. Composed with the gluing map, the integrand becomes
`(X, X') ↦ f (localMatricesHom r t S' X' + (localMatricesHom r t S X + Z))` by
`localMatricesHom_piFinsetUnion`. Integrability transfers along the measurable equivalence
(`MeasurePreserving.integrable_comp_emb`), and so does the integral
(`MeasurePreserving.integral_comp'`). Fubini's theorem on the product (`integral_prod`,
`Integrable.prod_right_ae`, `Integrable.integral_prod_left`) gives the three claims. The local
measures are σ-finite because each is an additive Haar measure on a second-countable locally
compact group.

## The semilocal integral over a disjoint union

`blockSwapSemilocalIntegral_union h hk` is the case `f = blockSwapTwistedKernel φ s g`: if the
kernel composed with `X ↦ localMatricesHom r t (S ∪ S') X + Z` is integrable for the product
measure at `S ∪ S'`, then the inner integrands are integrable for almost every family `X` at
`S`, the function `X ↦ blockSwapSemilocalIntegral r t S' φ s g (localMatricesHom r t S X + Z)`
is integrable for the product measure at `S`, and

```
blockSwapSemilocalIntegral r t (S ∪ S') φ s g Z
  = ∫ X, blockSwapSemilocalIntegral r t S' φ s g (localMatricesHom r t S X + Z)
      ∂(product at S).
```

The semilocal integrals are by definition the integrals in `integral_localMatricesHom_union`.

## One place at a time

### Definition

For a finite place `v`, a function `G : Mat → ℂ` and `Z ∈ Mat`,

```
blockSwapPlaceIntegral r t v G Z = ∫ x, G (localMatrix v x + Z) ∂localBlockSwapMeasure r t v,
```

the integral of `G` over the translates of `Z` by the local matrices at `v` (Bochner integral;
it is `0` when the integrand is not integrable).

### The semilocal integral at `insert v S`

`localMatricesHom_singleton_piUnique_symm v x`: the family on the singleton `{v}` whose value
is `x ∈ LocalMat v` (the inverse of Mathlib's `MeasurableEquiv.piUnique`) has
`localMatricesHom r t {v}` equal to `localMatrix v x`, since the sum over `{v}` has the single
term at `v` (`Fintype.sum_unique`).

`blockSwapSemilocalIntegral_insert hv hk`: for a finite place `v ∉ S`, if the kernel composed
with `X ↦ localMatricesHom r t (insert v S) X + Z` is integrable for the product measure at
`insert v S`, then

1. for almost every `x` for `localBlockSwapMeasure r t v`, the function
   `X' ↦ blockSwapTwistedKernel φ s g (localMatricesHom r t S X' + (localMatrix v x + Z))` is
   integrable for the product measure at `S`;
2. `x ↦ blockSwapSemilocalIntegral r t S φ s g (localMatrix v x + Z)` is integrable for
   `localBlockSwapMeasure r t v`;
3. ```
   blockSwapSemilocalIntegral r t (insert v S) φ s g Z
     = blockSwapPlaceIntegral r t v (blockSwapSemilocalIntegral r t S φ s g) Z
     = ∫ x, blockSwapSemilocalIntegral r t S φ s g (localMatrix v x + Z)
         ∂localBlockSwapMeasure r t v.
   ```

Proof: `insert v S = {v} ∪ S` (`Finset.insert_eq`) with `{v}` and `S` disjoint, so
`blockSwapSemilocalIntegral_union` applies with the first part `{v}`. Mathlib's
`measurePreserving_piUnique` says that evaluation at the unique point of `{v}` carries the
product measure on families at `{v}` to `localBlockSwapMeasure r t v`; its inverse is
measure preserving the other way. Composing with this inverse and using
`localMatricesHom_singleton_piUnique_symm` turns the almost-everywhere statement
(`QuasiMeasurePreserving.ae`), the integrability (`MeasurePreserving.integrable_comp_emb`) and
the integral (`MeasurePreserving.integral_comp'`) over families at `{v}` into the statements
over `LocalMat v`.
