# Fubini at one finite place for the adelic rectangular matrices

Throughout, `F` is a number field and `Mat` is the additive group of adelic
`(t + 1) × (r + 1)` matrices with its Borel σ-algebra. For a finite place `v`,
`LocalMat v` is the group of `(t + 1) × (r + 1)` matrices over the completion `F_v`, with
the product of the Borel σ-algebras of `F_v`, and `localBlockSwapMeasure r t v` is the
additive Haar measure on it for which the integral matrices have volume one
(`localBlockSwapMeasure_integralMatrices`). For a finite set `S` of finite places,
`integralOutside F r t S` is the set of adelic matrices whose entries are integral at every
finite place outside `S`. `localMatrix v X` is the adelic matrix with component `X` at `v`
and `0` at every other place, and `blockSwapLocalFiber v f Z X = f (localMatrix v X + Z)`.

## An abstract Fubini statement

`integral_setIntegral_add_hom` concerns commutative additive groups `G` and `H` with measurable
addition and subtraction on `G`, an additive left-invariant s-finite measure `μ` on `G`, an
s-finite measure `ν` on `H`, a measurable additive homomorphism `ι : H →+ G`, and measurable
sets `U`, `W ⊆ G` such that

```
ν {X | Y - ι X ∈ U} = 1_W(Y)    for every Y ∈ G.
```

For a measurable `f : G → ℂ` integrable on `W` for `μ`, it states that
`(Z, X) ↦ 1_U(Z) f (ι X + Z)` is integrable for `μ.prod ν` and

```
∫ Z in U, (∫ X, f (ι X + Z) ∂ν) ∂μ = ∫ Y in W, f Y ∂μ.
```

The proof passes to `K(X, Y) = 1_U(Y - ι X) f Y` on `H × G`. By Tonelli
(`lintegral_prod_symm`) and the fibre condition, the integral of `‖K‖` is the integral of
`‖f‖` over `W`. Translating `Z` by `ι X` (`lintegral_add_left_eq_self`) carries
`1_U(Z) f (ι X + Z)` to `K(X, ι X + Z)`, so both functions are integrable. The identity
follows from two exchanges of the order of integration (`integral_integral_swap`), the
translation `integral_add_left_eq_self` in between, and the fibre condition again.

## Continuity of the local embedding

`continuous_localAdele v` states that `localAdele v : F_v → 𝔸_F` is continuous. Its
finite-adele component takes values in the restricted product for the principal filter of
the complement of `{v}`: every component away from `v` is `0`, which is integral. That
restricted product carries the product topology (`RestrictedProduct.continuous_rng_of_principal`),
where the map is continuous coordinatewise, and its inclusion into the finite adeles is
continuous (`RestrictedProduct.continuous_inclusion`). `continuous_localMatrix v` applies this
entrywise.

## Definition

`localMatrixHom r t v : LocalMat v →+ Mat` is `localMatrix v` as an additive homomorphism
(`localMatrix_add`).

## The fibre volumes

For a finite set `A` of finite places, `v ∉ A` and an adelic matrix `Y`,
`localBlockSwapMeasure_fiber A v hv Y` states

```
localBlockSwapMeasure r t v {X | Y - localMatrix v X ∈ integralOutside F r t A}
  = (integralOutside F r t (Finset.cons v A hv)).indicator 1 Y.
```

The matrix `localMatrix v X` has component `0` at every place other than `v`. If `Y` is
integral outside `A ∪ {v}`, the set is therefore the translate of the integral matrices by the
component of `Y` at `v`, whose volume is one by translation invariance. Otherwise some place
`w ∉ A ∪ {v}` makes an entry of `Y - localMatrix v X` non-integral for every `X`, and the set
is empty.

## Fubini at one place

`setIntegral_integralOutside_cons_eq_setIntegral_localFiber` takes an additive left-invariant
s-finite measure `haar` on `Mat`, a finite set `A` of finite places, a finite place `v ∉ A`
and a measurable `f : Mat → ℂ` integrable on `integralOutside F r t (Finset.cons v A hv)`.
It concludes that for almost every `Z` in `integralOutside F r t A` the local fibre
`blockSwapLocalFiber v f Z` is integrable for `localBlockSwapMeasure r t v`, and

```
∫ Y in integralOutside F r t (Finset.cons v A hv), f Y ∂haar
  = ∫ Z in integralOutside F r t A,
      (∫ X, blockSwapLocalFiber v f Z X ∂localBlockSwapMeasure r t v) ∂haar.
```

It is `integral_setIntegral_add_hom` for `G = Mat`, `H = LocalMat v`,
`ι = localMatrixHom r t v`, `U = integralOutside F r t A` and
`W = integralOutside F r t (Finset.cons v A hv)`, with the fibre condition
`localBlockSwapMeasure_fiber`. The almost-everywhere integrability of the fibres comes from
the integrability on the product (`Integrable.prod_right_ae`), since the product integrand
equals the fibre at every `Z ∈ integralOutside F r t A`.

## Sources

Fubini's theorem for the decomposition of an adelic integral into a local integral at one
place and an integral over the remaining places is standard; it underlies the factorization
of the global intertwining operators of C. Mœglin and J.-L. Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), §II.1 pp. 643–644, into local
operators. The statements and proofs here are internal to the Library.
