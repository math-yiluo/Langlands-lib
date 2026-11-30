# Product integrability at the source compact (Waldspurger VI.2.2)

This module proves
`Langlands.HarishChandraSchwartz.RationalSourceProperPacketIntegrabilityStatement`
(stated in `RationalSourceSynthesisInputs`) as the theorem
`rationalSourceProperPacketIntegrability`. It contains three declarations, all in
the namespace `Langlands.HarishChandraSchwartz`:

| Declaration | Content |
| --- | --- |
| `integrable_prod_mul_of_le_weight` | a generic integrability criterion on a product `X × O` with `O` compact |
| `RationalSemistandard.exists_norm_sourceCoefficient_le_rationalXi` | Lemma VI.2.2 on an actual semistandard component: the coefficients of a smooth orbit section are bounded by `c Ξ(g)`, uniformly on the orbit |
| `rationalSourceProperPacketIntegrability` | the statement |

## Source

Waldspurger (2003), Lemme VI.2.2 (printed p. 298): for `ψ ∈ C^∞(𝒪, P)` there is
`C > 0` with `|E^G_P(ψ_ω)(g)| ≤ C Ξ(g)` for every `ω ∈ 𝒪` and every `g ∈ G`.
The source uses the resulting absolute convergence to exchange the two
integrals in VII.2 (printed p. 319) and in the proof of Lemme VIII.2.3
(printed p. 322). The statement records exactly this integrability, for the
Haar measure of `G(F)` giving `K` mass one and the orbit measure
`SourceMeasure.normalizedOrbitMeasure`.

## The coefficient bound

`RationalSemistandard.exists_norm_sourceCoefficient_le_rationalXi` takes a
semistandard index `p`, a Levi model, a cocharacter presentation, compact data
`d` with `d.compact = K`, a representation `pi` of the Levi that is square
integrable modulo a central subgroup `C`, and a smooth orbit section `v`. It
gives `c > 0` with

```
‖SourcePacket.coefficientMap hG model r d pi C hC mu hsq v ω g‖ ≤ c * rationalXi hK hPK g
```

for every `ω` in the orbit and every `g ∈ G(F)`. The proof:

1. `exists_standard_presentation hG hi p` writes `p` as a standard index
   `SemistandardSpectralIndex.ofStandard hG hi ξ hξ J` for a generic
   cocharacter `ξ` and a set `J` of simple roots of `ξ`; `J` is the root set of
   the finite set `I` of simple roots lying in `J`, so `p` is the standard index
   of `RationalPointFamily.rootSet i ξ I`.
2. `IsIwasawaPair.rationalChangeMinimal` moves the Iwasawa decomposition of `K`
   from the minimal parabolic of `ν` to that of `ξ`.
3. The generic theorem `exists_norm_unitaryOrbitCoefficientMap_le_xi_arbitraryCompact`
   (`StandardLeviOriginalOrbitXiBound`) gives the bound by the `Ξ` of the
   `ξ`-chamber. It follows the source's proof of Lemme VI.2.2: the Levi
   coefficients are bounded by the Levi `Ξ`, and the integral of that bound over
   the compact is compared with the `Ξ` of `G`. Its inputs are the Levi data `rationalLeviData`, the projected
   Levi compact `rationalProjectedLeviCompact` (compact, open, with its Iwasawa
   decomposition `isIwasawaPair_rationalProjectedLeviCompact`), the modulus
   normalizations `standardLeviMinimalModulusOf_eq_one_sourceCompact` and
   `rationalMinimalModulus_eq_one`, and the bound on the Levi coefficients
   `hasXiBoundedCoefficients_standardLeviProjectedCompact`, whose Cartan data
   come from the special compact of `hasSpecialPacketCompact hi ξ hG hξ`.
4. `rationalXi_changeMinimal` identifies the `Ξ` of the `ξ`-chamber with
   `rationalXi hK hPK`.

## The generic integrability criterion

`integrable_prod_mul_of_le_weight` assumes that `X` is second countable and
metrizable, with an s-finite measure, and that `O` is compact, with a finite
measure. Let `φ : X → ℂ` be continuous with `φ Ξ` integrable, where `Ξ ≥ 0`.
Let `D : O → ℂ` be continuous. Let `E : O → X → ℂ` be continuous in each
variable separately, with `‖E ω x‖ ≤ c Ξ(x)`. Then
`(x, ω) ↦ φ(x) (D(ω) E(ω, x))` is integrable on `X × O`. Joint strong
measurability comes from `stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable`
(Carathéodory functions). The density is bounded by some `B` on the compact
`O`, so the integrand is dominated by `B c ‖φ(x)‖ Ξ(x)`. This function depends
only on `x` and is integrable on the product because the measure on `O` is
finite (`Integrable.comp_fst`).

## The proof of the statement

The criterion is applied with the following data:

- `X = G(F)` with `RationalDynamicSource.ambientHaar K hK`.
- `O` is the orbit with `SourceMeasure.normalizedOrbitMeasure`, which is finite
  (`isFiniteMeasure_normalizedOrbitMeasure`) on a compact space
  (`SourcePacket.sourceOrbit_compactSpace`).
- `φ = conj ∘ test`, for the right test `GlobalSynthesis.properPacketRightTest`
  and the left test `GlobalSynthesis.properPacketLeftTest`. Both tests are
  elements of the Schwartz space and are continuous (`Space.continuous`).
- `D = GlobalForm.componentDensity`, which is continuous by
  `SourceForm.continuous_orbitDensity`.
- `E` is the coefficient map. It is continuous in `g` because it is locally
  constant, and continuous in `ω` by `SourcePacket.continuous_coefficient`. Its
  bound by `c Ξ` is the coefficient bound above with `(d t.1).compact = K`.

The integrability of `φ Ξ` is Lemma II.1.5. The theorem
`rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound` applies it with
the special compact of `hasSpecialPacketCompact hi ν hG hν` for the Cartan
covering. It gives `L2Weights` for `rationalXi hK hPK` and
`rationalHeight ρ` through `rationalL2Weights`. Since `Ξ` itself has tempered
growth (`‖Ξ(g)‖ ≤ Ξ(g) (1 + σ(g))^0`), `Space.integrable_mul` shows that
`conj(test) · Ξ` is integrable, applied to the Schwartz function
`Space.complexConj test`.

The proof does not use the cuspidality of `f`, the properness of `t`, the
special-vertex property of `K`, the normalization of the quotient Haar
measures or `(Q t).compact = K`. The integrability holds for every Schwartz
function and every full index once the compact pictures use `K`.

[Waldspurger (2003), Lemme VI.2.2, printed p. 298](https://doi.org/10.1017/S1474748003000082)
