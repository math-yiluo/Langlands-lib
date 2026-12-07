# The block-swap intertwining integral through local integrals at finitely many places

Throughout, `F` is a number field, `N = r + t + 2`, `GLG` is the general linear group
scheme of rank `N` over `F`, and `Mat` is the additive group of adelic `(t + 1) × (r + 1)`
matrices with its Borel σ-algebra. For a finite place `v`, `LocalMat v` is the group of
`(t + 1) × (r + 1)` matrices over the completion `F_v` with its Borel σ-algebra, and
`localBlockSwapMeasure r t v` is the additive Haar measure on it for which the integral
matrices have volume one. For a finite set `S` of finite places, `integralOutside F r t S` is
the set of adelic matrices whose entries are integral at every finite place outside `S`, and
`localMatricesHom r t S` sends a family `X : Π v : S, LocalMat v` to the adelic matrix
`∑ v : S, localMatrix v (X v)` with component `X v` at each `v ∈ S` and `0` at every other
place (`GeneralLinearResidualBlockSwapSemilocalFubini`).

The module combines `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul` of
`GeneralLinearResidualBlockSwapStandardIntegral` with
`setIntegral_integralOutside_eq_setIntegral_localMatrices` of
`GeneralLinearResidualBlockSwapSemilocalFubini`.

## Definition

For a finite set `S` of finite places, a function `φ` on `GL_N(𝔸)`, a complex `s`, a point
`g` of `GL_N(𝔸)` and an adelic matrix `Z`, `blockSwapSemilocalIntegral r t S φ s g Z` is

```
∫ X, blockSwapTwistedKernel φ s g (localMatricesHom r t S X + Z)
  ∂Measure.pi (fun v : S => localBlockSwapMeasure r t v),
```

the integral of the ordinary block-swap kernel over the families of local matrices at the
places of `S`, translated by `Z`, for the product of the local measures. Here
`blockSwapTwistedKernel φ s g Y = φ_s(w u'(Y) g)` with `w = openCellWeyl F r t`,
`u'(Y) = [[I_(t+1), Y], [0, I_(r+1)]]` and `φ_s` the twist of `φ` by the `s`-th power of the
block height (`twisted`). As for every Bochner integral in Lean, the value is `0` when the
integrand is not integrable.

## The integral on the line `s λ₁`

`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul_semilocal` has the hypotheses of
`blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul`:

- the additive adele quotient of `F` is compact;
- cuspidal realizations `T`, `T'` of ranks `r + 1` and `t + 1` with spectral
  presentations `D`, `D'`, a spectral presentation `Dd` of `dualRealization T'`, and a
  finite set `S` of finite places containing the exceptional sets of `D`, `D'` and `Dd`;
- `IsSection T T' φ` and `IsSphericalSectionOutside T T' S φ` for a function `φ` on
  `GL_N(𝔸)`.

It concludes that there is a real `σ` such that for every complex `s` with `σ < Re s` and
every adelic point `g` of `GLG` whose matrix `g' = adelicHomeomorph F N g` lies in
`GL_N(𝒪_w)` at every finite place `w ∉ S`, if `blockSwapTwistedKernel φ s g'` is measurable
and integrable for `rectangleMeasure F (t + 1) (r + 1)`, then:

- for almost every `Z` in `integralOutside F r t ∅` (for `rectangleMeasure F (t + 1) (r + 1)`)
  the function `X ↦ blockSwapTwistedKernel φ s g' (localMatricesHom r t S X + Z)` is
  integrable for `Measure.pi (fun v : S => localBlockSwapMeasure r t v)`;
- and

```
blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t φ)
    (s • lineParameter F r t) g
  = partialBlockSwapScalar D D' hD hD' s *
      ∫ Z in integralOutside F r t ∅, blockSwapSemilocalIntegral r t S φ s g' Z
        ∂rectangleMeasure F (t + 1) (r + 1).
```

`partialBlockSwapScalar D D' hD hD' s` is the quotient of the partial pair Euler products at
`s` and `s + 1` over the places outside `S`. The measurability hypothesis is used only by the
Fubini step; the statement does not derive it from the section hypotheses.

The proof takes `σ` from `blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul`, which
writes the left side as the scalar times the integral of the kernel over
`integralOutside F r t S`. It then rewrites that integral by
`setIntegral_integralOutside_eq_setIntegral_localMatrices` for the measure
`rectangleMeasure F (t + 1) (r + 1)`, which is additive left-invariant and s-finite by
instances of the Library (for example `rectangleMeasure_isAddLeftInvariant` in
`Langlands.Global.RankinSelberg.RectangleModulusProof` and `rectangleMeasure_sFinite` in
`Langlands.Global.RankinSelberg.UnfoldingDual`); the integrability on
`integralOutside F r t S` is the restriction of the integrability on all of `Mat`.

## Sources

The factorization of a global intertwining integral into local integrals at the finitely many
places where the data are ramified, after the unramified places contribute a quotient of
partial Euler products, follows C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de
GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), §I.1 pp. 606–607 and §II.1 pp. 643–644. The
statement and proof here are internal to the Library.
