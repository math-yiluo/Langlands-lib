# Fubini at a finite set of finite places for the adelic rectangular matrices

Throughout, `F` is a number field and `Mat` is the additive group of adelic
`(t + 1) × (r + 1)` matrices with its Borel σ-algebra. For a finite place `v`,
`LocalMat v` is the group of `(t + 1) × (r + 1)` matrices over the completion `F_v`, and
`localBlockSwapMeasure r t v` is the additive Haar measure on it for which the integral
matrices have volume one (`localBlockSwapMeasure_integralMatrices`). For a finite set `S` of
finite places, `integralOutside F r t S` is the set of adelic matrices whose entries are
integral at every finite place outside `S`; `integralOutside F r t ∅` consists of the adelic
matrices integral at every finite place, with no condition at the archimedean places.
`localMatrix v X` is the adelic matrix with component `X` at `v` and `0` at every other place,
and `matrixComponent w Y` is the component at the finite place `w` of an adelic matrix `Y`.

This module extends `setIntegral_integralOutside_cons_eq_setIntegral_localFiber` of
`GeneralLinearResidualBlockSwapPlaceFubini`, which removes one place, to all the places of
`S` at once, with the product of the local measures.

## Definition

`localMatricesHom r t S` is the additive homomorphism from the families
`X : Π v : S, LocalMat v` of local matrices at the places of `S` to `Mat` given by

```
localMatricesHom r t S X = ∑ v : S, localMatrix v (X v).
```

`continuous_localMatricesHom S` states that it is continuous, by `continuous_localMatrix` for
each summand.

## Components

`matrixComponent_localMatricesHom S X w` states that the component at a finite place `w` of
`localMatricesHom r t S X` is `X w` if `w ∈ S` and `0` otherwise (the statement is a dependent
`if` with the classical decision of `w ∈ S`). The component map is additive
(`matrixComponent_add`), and the summand at `v` has component `X v` at `v`
(`matrixComponent_localMatrix`) and `0` at every other place
(`matrixComponent_localMatrix_of_ne`).

## The fibre volumes

`pi_localBlockSwapMeasure_fiber S Y` states

```
Measure.pi (fun v : S => localBlockSwapMeasure r t v)
    {X | Y - localMatricesHom r t S X ∈ integralOutside F r t ∅}
  = (integralOutside F r t S).indicator 1 Y.
```

If `Y` is integral outside `S`, the set is the product over `v ∈ S` of the translates of the
integral matrices by `matrixComponent v Y`: away from `S` the component of
`Y - localMatricesHom r t S X` is that of `Y`, and at `v ∈ S` it is
`matrixComponent v Y - X v`. Each factor has volume one by translation invariance, and
`Measure.pi_pi` gives the product. If `Y` is not integral outside `S`, some place `w ∉ S`
makes an entry of `Y - localMatricesHom r t S X` non-integral for every `X`, and the set is
empty.

## Fubini at the places of `S`

`setIntegral_integralOutside_eq_setIntegral_localMatrices` takes an additive left-invariant
s-finite measure `haar` on `Mat`, a finite set `S` of finite places and a measurable
`f : Mat → ℂ` integrable on `integralOutside F r t S`. It concludes that for almost every `Z`
in `integralOutside F r t ∅` the function `X ↦ f (localMatricesHom r t S X + Z)` is integrable
for `Measure.pi (fun v : S => localBlockSwapMeasure r t v)`, and

```
∫ Y in integralOutside F r t S, f Y ∂haar
  = ∫ Z in integralOutside F r t ∅,
      (∫ X, f (localMatricesHom r t S X + Z)
        ∂Measure.pi (fun v : S => localBlockSwapMeasure r t v)) ∂haar.
```

It is `integral_setIntegral_add_hom` of `GeneralLinearResidualBlockSwapPlaceFubini` for
`G = Mat`, `H = Π v : S, LocalMat v`, `ι = localMatricesHom r t S`,
`U = integralOutside F r t ∅` and `W = integralOutside F r t S`, with the fibre condition
`pi_localBlockSwapMeasure_fiber`. The almost-everywhere integrability comes from the
integrability on the product (`Integrable.prod_right_ae`), since the product integrand equals
`f (localMatricesHom r t S X + Z)` at every `Z ∈ integralOutside F r t ∅`.

## Sources

The decomposition of an adelic integral into local integrals at finitely many places and an
integral over the matrices integral at every finite place is the standard first step in the
factorization of global intertwining operators into local ones, as in C. Mœglin and
J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989),
§II.1 pp. 643–644. The statements and proofs here are internal to the Library.
