# Joint integrability of the block-swap kernel at the infinite places and at `S`

Throughout, `F` is a number field, `Mat` is the additive group of adelic `(t + 1) × (r + 1)`
matrices and `MatInf` the group of `(t + 1) × (r + 1)` matrices over the infinite adeles, both
with their Borel σ-algebras. For a finite place `v`, `LocalMat v` is the group of
`(t + 1) × (r + 1)` matrices over the completion `F_v`, with the Haar measure
`localBlockSwapMeasure r t v` giving the integral matrices volume one. For a finite set `S` of
finite places:

- `integralOutside F r t S` is the set of adelic matrices integral at every finite place
  outside `S`, so `integralOutside F r t ∅` consists of the adelic matrices integral at every
  finite place;
- `localMatricesHom r t S X = ∑ v : S, localMatrix v (X v)` is the adelic matrix with component
  `X v` at each `v ∈ S` and `0` elsewhere (`GeneralLinearResidualBlockSwapSemilocalFubini`);
- `archimedeanPart F r t Y` is the archimedean component `Y_∞` of an adelic matrix, and
  `archimedeanMatrix F r t X_∞` is the adelic matrix with archimedean component `X_∞` and
  every finite component `0`;
- `archimedeanOpenCellHaar F r t` is the additive Haar measure on `MatInf` of
  `CuspidalPairEisensteinArchimedeanNumeratorStatement`, and
  `rectangleMeasure F (t + 1) (r + 1)` is the additive Haar measure on `Mat` used for the
  block-swap integral.

`blockSwapTwistedKernel φ s g Y` is the value of the `s`-twisted section `φ` at
`openCellWeyl F r t * openCellUnipotent F r t Y * g`
(`GeneralLinearResidualBlockSwapSectionFiber`), whose integral over `Mat` is the
block-swap intertwining integral of `φ` at `s` and `g`.

The module transports the integrability of this kernel on `Mat` to the semilocal product
`MatInf × Π v : S, LocalMat v`, which is the domain of integration of the factorization of the
block-swap integral into an archimedean integral and local integrals at the places of `S`.

## Definition

`matrixComponentsAt r t S Z : Π v : S, LocalMat v` is the family of components
`matrixComponent v Z` of an adelic matrix `Z` at the places `v ∈ S`.
`continuous_matrixComponentsAt S` states that it is continuous, by
`continuous_matrixComponent` at each place.

## The archimedean image of a restricted Haar measure

`exists_map_archimedeanPart_restrict_integralOutside μ` takes an additive Haar measure `μ` on
`Mat` and gives `κ : ℝ≥0` with `κ ≠ 0` and

```
(μ.restrict (integralOutside F r t ∅)).map (archimedeanPart F r t)
  = κ • archimedeanOpenCellHaar F r t.
```

Write `R = integralOutside F r t ∅` and `ν` for the image measure. Translating by
`archimedeanMatrix F r t X₀` preserves `R` in both directions and shifts the archimedean part
by `X₀`, so the preimage under `archimedeanPart` of a translate `X₀ + A`, intersected with
`R`, is a translate of the preimage of `A` intersected with `R`; translation invariance of `μ`
makes `ν` additively left invariant. A compact set `K ⊆ MatInf` has preimage in `R` contained
in the image of `K × W`, where `W` is the compact set of matrices with entries in the integral
finite adeles, under the continuous map pairing the archimedean and finite parts, so `ν` is
finite on compact sets. Uniqueness of Haar measure (`Measure.isAddLeftInvariant_eq_smul`) gives
`ν = κ • archimedeanOpenCellHaar F r t` with `κ` the Haar scalar factor. Finally `κ ≠ 0`:
otherwise `ν` would vanish, hence `μ R = 0`, whereas `R` is open and contains `0`, so has
positive Haar measure.

## The kernel at a shifted point

`blockSwapTwistedKernel_localMatricesHom_add_of_mem hφ hsph s hg hZ X` takes a section `φ`
(`hφ : IsSection T T' φ`) spherical outside `S` (`hsph : IsSphericalOutside F r t S φ`),
a point `g` whose components outside `S` are integral, a matrix `Z ∈ integralOutside F r t ∅`
and `X : Π v : S, LocalMat v`. It states

```
blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)
  = blockSwapTwistedKernel φ s g
      (archimedeanMatrix F r t (archimedeanPart F r t Z)
        + localMatricesHom r t S (matrixComponentsAt r t S Z + X)).
```

The difference `Z' = Z - archimedeanMatrix (Z_∞) - localMatricesHom (Z_S)` has archimedean part
`0`, components `0` at the places of `S`, and integral components outside `S`. The two
arguments differ by `Z'`, and `blockSwapTwistedKernel_add_of_integral` of
`GeneralLinearResidualBlockSwapArchimedeanReduction` states that adding such a matrix does not
change the kernel.

## Joint integrability

`integrable_blockSwapTwistedKernel_archimedeanMatrix_add_localMatricesHom hφ hsph s hg hm hi`
has the hypotheses of the previous statement, together with the measurability `hm` of
`blockSwapTwistedKernel φ s g` and its integrability `hi` for
`rectangleMeasure F (t + 1) (r + 1)`. It concludes that

```
(X_∞, X) ↦ blockSwapTwistedKernel φ s g
             (archimedeanMatrix F r t X_∞ + localMatricesHom r t S X)
```

is integrable for `(archimedeanOpenCellHaar F r t).prod (Measure.pi fun v : S => localBlockSwapMeasure r t v)`.

The proof has four steps. Write `μ = rectangleMeasure F (t + 1) (r + 1)`, `U = integralOutside
F r t ∅` and `π_S` for the product of the local measures; `μ` is an additive Haar measure, being
a positive multiple of `openCellHaar F r t`.

1. **Fubini at `S`.** `integral_setIntegral_add_hom` of `GeneralLinearResidualBlockSwapPlaceFubini`,
   with the fibre volumes `pi_localBlockSwapMeasure_fiber S`, gives the integrability of
   `(Z, X) ↦ K (localMatricesHom r t S X + Z)` for `(μ.prod π_S).restrict (U ×ˢ univ)`, which
   is `(μ.restrict U).prod π_S`. Here `K = blockSwapTwistedKernel φ s g`.
2. **The kernel identity.** Almost every point of `(μ.restrict U).prod π_S` has first coordinate
   in `U`, so by the previous section the integrand equals `h ∘ Ψ` almost everywhere, where
   `h (X_∞, X) = K (archimedeanMatrix F r t X_∞ + localMatricesHom r t S X)` and
   `Ψ (Z, X) = (Z_∞, matrixComponentsAt r t S Z + X)`.
3. **Change of variables.** `Ψ` is a skew product over `archimedeanPart`: on each fibre it is
   the translation `X ↦ Z_S + X`, which preserves `π_S` (`map_add_left_eq_self`).
   `MeasurePreserving.skew_product` and the previous section show that `Ψ` carries
   `(μ.restrict U).prod π_S` to `(κ • archimedeanOpenCellHaar F r t).prod π_S`, so `h` is
   integrable for the latter measure.
4. **Scaling.** By `Measure.prod_smul_left` that measure is `κ • ((archimedeanOpenCellHaar F r
   t).prod π_S)`, and multiplying by `κ⁻¹` (`Integrable.smul_measure_nnreal`, `κ ≠ 0`) gives
   the integrability for `(archimedeanOpenCellHaar F r t).prod π_S`.

## Sources

The factorization of a global intertwining integral into an archimedean integral and local
integrals at the finitely many places where the data ramify, with the unramified places
contributing through the integral matrices, is the standard first step in the normalization of
global intertwining operators: C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*,
Ann. Sci. École Norm. Sup. (4) 22 (1989), §I.1 pp. 606–607 and §II.1 pp. 643–644. The
statements and proofs here, including the integrability transfer to the semilocal product, are
internal to the Library.
