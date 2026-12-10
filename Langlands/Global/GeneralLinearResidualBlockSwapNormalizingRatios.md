# Local normalizing ratios of the block swap

In the global normalization of the block-swap constant term (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989): the normalization is defined in §I.1, p. 607, and used in the proof of Lemma III.1), the unnormalized global intertwining operator is the product of the local normalizing scalars and the normalized local operators. Over the places of a finite set, the product of the local ratios of normalizing numerator to normalizing denominator is the quotient of partial `L`-functions times `ε`-factors that the partial normalization leaves out.

The module `GeneralLinearResidualBlockSwapNormalizedFactorization` proves the factorization `blockSwapArchimedeanIntegral_normalized`. It uses the archimedean normalizing scalars `archimedeanBlockSwapNormalizingNumerator Sys ds i s` and `archimedeanBlockSwapNormalizingDenominator Sys ds a i s`, read at `placeParameter r t s`, and the finite ones `finiteBlockSwapNormalizingNumerator e v s` and `finiteBlockSwapNormalizingDenominator e v s` (module `GeneralLinearResidualBlockSwapFiniteNormalizationAssembly`), read at the balanced parameter `balancedTwoBlockParameter s`. The module `GeneralLinearResidualBlockSwapLocalScalars` defines the local scalar product `blockSwapLocalScalarProduct S dR dC aR aC L ε x` of the two-block ratios at a point `x : Fin 2 → ℂ` and identifies it with the omitted scalar `blockSwapOmittedScalar D E (x 0 - x 1)`, where `blockSwapOmittedScalar D E z = D (z + 1) / (D z * E z)` (module `GeneralLinearResidualBlockSwapCompletedNormalization`). This module connects the two: all these scalars depend only on the difference of the two coordinates, which is `s` for both parameters.

Throughout, `τ = swap 0 1` is the interchange of the two blocks; its only inversion is `(0, 1)`.

## Definitions

- `standardPlaceSystem i`: the parameter system at the indexed infinite place `i : Index F`. It is `realParameterSystem` at a real place `.inl v` and `complexParameterSystem` at a complex place `.inr v`.
- `standardPlaceParams dR dC i`: the two-block parameters at `i`, given by `dR v` at a real place `v` and by `dC v` at a complex place `v`. Here `dR v : Fin 2 → List RealBlock` and `dC v : Fin 2 → List ComplexCharacterData`.
- `standardPlaceUnits aR aC i`: the unit at `i`, given by `aR v : ℝˣ` at a real place and by `aC v : ℂˣ` at a complex place.

## Results

### The two-block normalizing scalars

For a parameter system `S` over `K = ℝ` or `ℂ`, two-block parameters `ds`, a unit `a` and a point `x : Fin 2 → ℂ`:

- `archimedeanNormalizingNumerator_swap`: the archimedean normalizing numerator of `τ` at `x` is `(S.pairL (ds 0) ((ds 1).map S.dual)).denominator (1 + (x 0 - x 1))`.
- `archimedeanNormalizingDenominator_swap`: the archimedean normalizing denominator of `τ` at `x` is `(S.pairL (ds 0) ((ds 1).map S.dual)).denominator (x 0 - x 1)` times the pair `ε`-factor `S.pairEpsilon (ds 0) ((ds 1).map S.dual) a (x 0 - x 1)`.

For a finite place with topological data `T` (residue cardinality `q`), polynomials `L` and `ε`-data `ε`:

- `finiteNormalizingNumerator_swap`: the finite normalizing numerator of `τ` at `x` is `(L 0 1).eval (spectralPoint q (1 + (x 0 - x 1)))`.
- `finiteNormalizingDenominator_swap`: the finite normalizing denominator of `τ` at `x` is `(L 0 1).eval (spectralPoint q (x 0 - x 1))` times `epsilonMonomial q (ε 0 1).1 (ε 0 1).2 (x 0 - x 1)`.

Two coordinate identities: `vecCons_zero_sub` (the difference of the coordinates of `![s, 0]` is `s`) and `balancedTwoBlockParameter_sub'` (the difference of the coordinates of `balancedTwoBlockParameter s` is `s`).

### The standard parameter systems

- `differentiable_standardPlaceSystem_pairEpsilon`: the pair `ε`-factors of `standardPlaceSystem i` are entire functions.
- `standardPlaceSystem_pairL_denominator_ne_zero`: the denominator of the pair `L`-factor of `standardPlaceSystem i` for lists `xs`, `ys` does not vanish at `z` when `0 < Re z + exponentRe x + exponentRe y` for all `x ∈ xs`, `y ∈ ys`.

These are the hypotheses `hε` and `hL` of `blockSwapArchimedeanIntegral_normalized` for the standard systems.

### The normalizing scalars as functions of `s`

- `archimedeanBlockSwapNormalizingNumerator_eq`, `archimedeanBlockSwapNormalizingDenominator_eq`: for any parameter systems `Sys`, parameters `ds` and units `a`, the archimedean normalizing numerator and denominator of the block swap at `s` are the two-block ones of `τ` at `![s, 0]`.
- `finiteBlockSwapNormalizingNumerator_eq`, `finiteBlockSwapNormalizingDenominator_eq`: for a factor choice `e` and a finite place `v`, the finite normalizing numerator and denominator at `s` are the two-block ones of `τ` at `![s, 0]` for the canonical topological data of `padicField v`, the polynomials `fun _ _ => e.lPolynomial v` and the `ε`-data `fun _ _ => e.epsilon v`.

### Nonvanishing of the normalizing denominators

- `exists_archimedeanBlockSwapNormalizingDenominator_ne_zero`: if the pair `L`-factors of every `Sys i` are regular on the right half-planes cut out by the exponents (as in `standardPlaceSystem_pairL_denominator_ne_zero`), there is `c` such that `archimedeanBlockSwapNormalizingDenominator Sys ds a i s ≠ 0` for all `i` and all `s` with `c < Re s`.
- `exists_finiteBlockSwapNormalizingDenominator_ne_zero`: for every finite set `S` of finite places there is `c` such that `finiteBlockSwapNormalizingDenominator e v s ≠ 0` for all `v ∈ S` and all `s` with `c < Re s`.

### The product of the local ratios

Let `dR`, `dC` be real and complex two-block parameters, `aR`, `aC` units, `e` a factor choice and `S` a finite set of finite places. Write `R(s)` for the product over the indexed infinite places `i` of `archimedeanBlockSwapNormalizingNumerator / archimedeanBlockSwapNormalizingDenominator` at `s`, for `standardPlaceSystem`, `standardPlaceParams dR dC` and `standardPlaceUnits aR aC`, times the product over `v ∈ S` of `finiteBlockSwapNormalizingNumerator e v s / finiteBlockSwapNormalizingDenominator e v s`. Division is totalized.

- `blockSwapNormalizingRatios_eq_localScalarProduct`: `R(s) = blockSwapLocalScalarProduct S dR dC aR aC (fun v _ _ => e.lPolynomial v) (fun v _ _ => e.epsilon v) ![s, 0]`.
- `blockSwapNormalizingRatios_eq_omittedScalar` (**the local normalizing ratios give the omitted scalar**): `R(s) = blockSwapOmittedScalar D E s`. Here `D = omittedPairDenominator (FinitePairLChoice.ofFactorChoice e) S …` and `E = completedPairEpsilonProduct e S … aR aC` are the pair data of the completion: the parameters of the first block against the duals of the parameters of the second block, `fun v => dR v 0` against `fun v => (dR v 1).map realParameterSystem.dual`, and likewise for `dC`.

## Proofs

- The four two-block formulas unfold the normalizing numerator or denominator, a product over the inversions of `τ`. That set is `{(0, 1)}` by `permutationInversions_blockSwap` (module `GeneralLinearResidualBlockSwapFiniteNormalizationAssembly`), so the product has one factor.
- The four identities in `s` apply the two-block formula at both points and rewrite the differences of coordinates: `placeParameter_sub` (module `CuspidalPairEisensteinJointFactorization`), `balancedTwoBlockParameter_sub'` and `vecCons_zero_sub`.
- `differentiable_standardPlaceSystem_pairEpsilon` and `standardPlaceSystem_pairL_denominator_ne_zero` split on the place: `realPairEpsilon_differentiable` and `complexPairEpsilon_differentiable` (module `NormalizePresentation`), `realPairLFactorRightHalfPlaneRegularity` and `complexPairLFactorRightHalfPlaneRegularity`.
- `exists_archimedeanBlockSwapNormalizingDenominator_ne_zero`: at the place `i`, let `b i` be the sum of `|exponentRe x|` over `x ∈ ds i 0`, plus the sum of `|exponentRe y|` over `y ∈ (ds i 1).map dual`. Take `c = ∑ i |b i|`; then `b i < Re s` by `BlockSwapCleared.lt_of_sum_abs_lt`. By the two-block formula the denominator is the pair `L`-denominator at `s` times a unit. Each `|exponentRe x|` is at most its sum (`List.single_le_sum`), so `0 < Re s + exponentRe x + exponentRe y` and the regularity hypothesis applies.
- `exists_finiteBlockSwapNormalizingDenominator_ne_zero`: at each `v ∈ S`, the constant coefficient of `e.lPolynomial v` is `1` (from `e.lPolynomial_spec`), so the polynomial is nonzero. The residue cardinality is greater than `1`. `exists_eval_spectralPoint_one_add_ne_zero` gives `M v` with `(e.lPolynomial v).eval (spectralPoint q (1 + w)) ≠ 0` for `M v < Re w`. Apply it to `w = s - 1` when `M v + 1 < Re s`. The `ε`-monomial does not vanish (`epsilonMonomial_ne_zero`). Take `c = ∑ v |M v + 1|` and use `BlockSwapCleared.lt_of_sum_abs_lt`.
- `blockSwapNormalizingRatios_eq_localScalarProduct`: split the product over `Index F` into real and complex places (`Fintype.prod_sum_type`) and the product over `S` into one over its elements (`Finset.prod_coe_sort`). Then compare factor by factor with the four identities in `s`. At `.inl v` and `.inr v`, `standardPlaceSystem`, `standardPlaceParams` and `standardPlaceUnits` reduce to the real and complex data.
- `blockSwapNormalizingRatios_eq_omittedScalar`: rewrite with the previous result and with `blockSwapOmittedScalar_eq_localScalarProduct` (module `GeneralLinearResidualBlockSwapLocalScalars`) at `![s, 0]`, whose hypotheses `L v 0 1 = e.lPolynomial v` and `ε v 0 1 = e.epsilon v` hold by definition. Then `vecCons_zero_sub`.
