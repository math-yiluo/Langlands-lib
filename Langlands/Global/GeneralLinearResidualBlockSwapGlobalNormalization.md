# The archimedean block-swap integral as the omitted scalar times a normalized value

In §III.1 of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989),
p. 650, the global intertwining operator is written as `M(σ⁻¹, σs) = r(σ⁻¹, σs) N(σ⁻¹, σs)`,
where `r` is the global normalizing scalar and applying the normalized operator `N` to a
section unramified outside a finite set `S` of places amounts to applying the product of the
local normalized operators at the places of `S`. This module proves that identity for the
interchange of the two blocks of `GL_{r+1} × GL_{t+1}`, in the following form: the archimedean
block-swap integral at `S` equals the omitted scalar of the completed pair data (the part of the
global normalizing scalar coming from the places of `S` and the infinite places) times an explicit
normalized value built from local normalized operators, on a right half-plane.

## Setting

`F` is a number field with compact adele quotient, `T`, `T'` are cuspidal realizations of ranks
`r + 1` and `t + 1`, `D` and `Dd` are spectral presentations of `T` and of the dual realization of
`T'`, `S` is a finite set of finite places, and `π i` are the two-block archimedean
representations at the indexed infinite places `i`, identified with the place models of the two
cusp forms by `e₀`, `e₁`. The parameters are `placeParameter r t s` at the infinite places and
the balanced two-block parameter of `s` at the places of `S`. The standard parameter systems
are `standardPlaceSystem i` (the real system at real places, the complex system at complex
places), with block parameters `standardPlaceParams dR dC i` and additive-character units
`standardPlaceUnits aR aC i`.

## The global normalized value

`blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf` is, for local Haar
measures `μS v` and `μ i`, normalized presentations `Q v` at the places of `S` and `P i` at the
infinite places, constants `cf v` and `κ i`, a point `g` and flat data `(Λ, f_fin, f_inf)`, the
quotient

```
jointCellFactor r t μ · (∏_{v ∈ S} determinantTwist v s (padicBlockSwapPoint v 0 g))
    · (∏_{v ∈ S} padicBlockSwapMeasureRatio v (μS v))
    · heightPower F r t s (blockSwapFiniteBase r t S g)
    · (∏_v cf v) · (∏_i κ i ^ #inv)
    · blockSwapFlatNormalizedSum e₀ e₁ D Dd S (finiteBlockSwapNormalizedValues D Dd S Q)
        (archimedeanBlockSwapNormalizedOperators P) s g Λ f_fin f_inf
  / ((∏_{v ∈ S} (Q v).denAt (balancedTwoBlockParameter s)) · ∏_i (P i).den (placeParameter r t s)),
```

where `#inv` is the number of inversion coordinates of the interchange of the two blocks. It is
the right side of the normalized factorization `blockSwapArchimedeanIntegral_normalized` with the
normalizing numerators removed, divided by the denominators of the normalized presentations.

`BlockSwapGlobal.eq_mul_div` is the elementary identity used to clear denominators: for complex
numbers with `FD, QD, AD, PD ≠ 0`, if `FD·QD·(AD·PD)·I = J·(Dt·(H·(CF·FN·(K·AN)·X)))`, then
`I = AN/AD · FN/FD · (J·(Dt·(H·(CF·K·X)))/(QD·PD))`.

## The main theorem

`blockSwapArchimedeanIntegral_eq_omittedScalar_mul e S hI hA hφ hsph μS hμS μ hJ dR dC aR aC hP`
assumes the hypotheses of `blockSwapArchimedeanIntegral_normalized` for the standard parameter
systems — a finite pair factor choice `e`, irreducible admissible components of `Dd` at the places
of `S`, the Haar measures `μS v` of the self-dual measures of `e`, the flat factorization
`JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ`, and normalized presentations
with witnesses `IsNormalizedPresentationWith (standardPlaceSystem i) (standardPlaceUnits aR aC i)
swapBlocks (π i) (standardPlaceParams dR dC i) (P₀ i) (P' i)` — together with `IsSection T T' φ`
and `IsSphericalOutside F r t S φ`. It gives normalized presentations `Q₀ v`, `Q v` with the
certificate `IsNormalizedPresentationWith` for the pair factors of `e` and nonzero constants
`cf v`, normalized presentations `P i` with the same certificates as `P' i` and positive constants
`κ i` with `μ i = κ i • μ_{ψ_{a i}}`, and a real `a₁`, such that:

- for `a₁ < Re s`, every `Q v` is regular at the balanced parameter of `s` and every `P i` at
  `placeParameter r t s`;
- for every `g` lying in `GL_N(𝒪_w)` at every finite place `w ∉ S` there are flat data
  `(d, f_fin, Λ, f_inf)` such that for every `s` with `a₁ < Re s` at which
  `blockSwapTwistedKernel φ s g` is integrable for `rectangleMeasure F (t + 1) (r + 1)`,

```
blockSwapArchimedeanIntegral r t S φ s g
  = blockSwapOmittedScalar (omittedPairDenominator (ofFactorChoice e) S dR₀ dR₁* dC₀ dC₁*)
        (completedPairEpsilonProduct e S dR₀ dR₁* dC₀ dC₁* aR aC) s
    · blockSwapGlobalNormalizedValue e₀ e₁ D Dd S μS μ Q P cf κ s g Λ f_fin f_inf,
```

where `dR₀ v = dR v 0`, `dR₁* v` is the list of duals of `dR v 1`, and similarly for `dC`.

## Proof

`blockSwapArchimedeanIntegral_normalized`, applied with `standardPlaceSystem`, the entire
`ε`-factors `differentiable_standardPlaceSystem_pairEpsilon` and the right half-plane regularity
`standardPlaceSystem_pairL_denominator_ne_zero`, gives `Q₀`, `Q`, `cf`, `P`, `κ`, a threshold and,
for each `g`, flat data with clause (ii) of the factorization. Further thresholds come from:

- `exists_isIntertwiningIntegral_archimedeanBlockSwapIntertwiningOperator`, applied to the
  certificates of `P i` and to `μ i = κ i • μ_{ψ_{a i}}`: the operators
  `archimedeanBlockSwapIntertwiningOperator P₀ κ i s` are intertwining integrals for `μ i`;
- `exists_archimedeanBlockSwapNormalizingDenominator_ne_zero` and
  `exists_finiteBlockSwapNormalizingDenominator_ne_zero`: the normalizing denominators do not
  vanish.

Let `a₁` be the maximum of the four thresholds. For `a₁ < Re s` and `g` integral outside `S`,
the joint integrability required by clause (ii) follows from the integrability on the rectangle
by `integrable_blockSwapTwistedKernel_archimedeanMatrix_add_localMatricesHom`, the kernel being
measurable because it is continuous (`continuous_blockSwapTwistedKernel`). Clause (ii) with these
intertwining integrals gives the cleared identity; splitting its products
(`Finset.prod_mul_distrib`), writing the omitted scalar as the product of the local normalizing
ratios (`blockSwapNormalizingRatios_eq_omittedScalar`, then `Finset.prod_div_distrib`), and
clearing the four nonzero products of denominators (`BlockSwapGlobal.eq_mul_div`, the
denominators of `Q v` and `P i` being nonzero by the regularity clause) gives the identity.
