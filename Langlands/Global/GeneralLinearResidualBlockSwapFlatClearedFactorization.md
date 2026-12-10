# The s-uniform cleared factorization of the archimedean block-swap integral

The module `CuspidalPairEisensteinJointFlat` states and proves `JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ`: there is `a` such that for every `g` the archimedean block-swap integral of `φ` at `g` is, for `Re s > a`, a sum of joint transports of the values of Shahidi's operators (at the places of `S`) and of the open-cell forms of the archimedean intertwining integrals (at the infinite places), applied to flat data `f_fin`, `f_inf` chosen at the base parameter `0`, independently of `s`.

In the global normalization of the block-swap constant term (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989): the normalization is defined in §I.1, p. 607, and used in the proof of Lemma III.1), each local unnormalized operator is a quotient of scalars times a normalized operator. This module combines the flat factorization with families of such cleared local identities, valid for `Re s > a₀`, and obtains a cleared factorization in which the flat data and the bound do not depend on `s`. The module `GeneralLinearResidualBlockSwapClearedFactorization` does the same at a single `s` for data depending on `s`; the present form is the one needed to study the normalized sum as a function of `s`.

## Definition

- `blockSwapFlatNormalizedSum e₀ e₁ D Dd S Y Z s g Λ f_fin f_inf`. Here `Y v s y f` is a vector of `PairSpace D Dd v` for each place `v ∈ S`, parameter `s`, point `y` of the local group and section `f` of Shahidi's source space at `s`, and `Z i s` maps the `K`-finite vectors of the induced representation of `π i` at `placeParameter r t s` to those of the swapped induced representation at the permuted parameter. The definition is `blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ` of the vectors
  - `Y v s (padicBlockSwapPoint v 0 g) (padicFlatShift D Dd v 0 s (f_fin j v))`, the values of `Y v s` on the flat shifts of `f_fin j v` to `s`, and
  - `Z i s (flatTransport … (placeParameter r t 0) (placeParameter r t s) (f_inf j i))`, the images under `Z i s` of the flat transports of `f_inf j i` to `s`.

## Results

- `BlockSwapCleared.mul_mul_mul_mul_of_mul_eq`: from `p * x = y`, `p * (c * (k * (h * x))) = c * (k * (h * y))`.
- `CuspidalPairEisenstein.blockSwapArchimedeanIntegral_flat_cleared` (**s-uniform cleared factorization**). Let `μS v` be additive Haar measures on the local `(t + 1) × (r + 1)` matrices at the places of `S` and `μ i` additive Haar measures on the fields `placeField i`, and assume `JointBlockSwapFlatFactorizationStatement r t e₀ e₁ D Dd S φ μS μ`. Let `a₀` be real, `den num : S → ℂ → ℂ`, `denInf numInf : Index F → ℂ → ℂ`, and `Y`, `Z` as above. Suppose that for every `s` with `a₀ < Re s`:
  - (hY) at each `v ∈ S`, for every section `f` in the convergence domain `shahidiSourceDomain hm hn s (π₁ v) (π₂ v) (μS v)` and every point `y`, `den v s` times the value at `y` of Shahidi's operator applied to `f`, read in `PairSpace D Dd v` through `pairFlip.symm`, is `num v s • Y v s y f`;
  - (hZ) at each infinite place `i`, for every `A` with `IsIntertwiningIntegral (μ i) swapBlocks (π i) (placeParameter r t s) A` and every `f`, `denInf i s • openCellIntertwining A f = numInf i s • Z i s f`.

  Then there is `a` such that for every `g` there are `d`, `f_fin`, `Λ`, `f_inf` such that for every `s`:
  - (i) the expansion of the twisted form `twisted φ s` on the joint flat sections holds at `s`, as in clause (i) of the flat statement;
  - (ii) if `a < Re s`, then every flat shift `padicFlatShift D Dd v 0 s (f_fin j v)` lies in the convergence domain, and, whenever the joint kernel is integrable and `A i` are intertwining integrals for `μ i` at `placeParameter r t s` for all `i`, `(∏_v den v s)(∏_i denInf i s)` times `blockSwapArchimedeanIntegral r t S φ s g` is the product of the following factors:
    - the archimedean cell constant `jointCellFactor r t μ`;
    - the product over `v ∈ S` of the determinant characters at `padicBlockSwapPoint v 0 g` and the measure ratios `padicBlockSwapMeasureRatio v (μS v)`;
    - the height scalar `heightPower F r t s (blockSwapFiniteBase r t S g)`;
    - `(∏_v num v s)(∏_i numInf i s)`;
    - `blockSwapFlatNormalizedSum e₀ e₁ D Dd S Y Z s g Λ f_fin f_inf`.

  The bound is `a = max a' a₀`, where `a'` is the bound of the flat statement; the data `d`, `f_fin`, `Λ`, `f_inf` are those of the flat statement and do not depend on `s`.

## Proof

Take the bound `a'` and, for `g`, the data of `JointBlockSwapFlatFactorizationStatement`; clause (i) is copied. For `Re s > max a' a₀`, clause (ii) of the flat statement gives the membership of the flat shifts and, under the integrability and intertwining hypotheses, the factorization of the integral as the cell constant times the product over `S` times the height scalar times the sum of joint transports of the unnormalized local values. Multiplying by the product of the denominators and moving it past the three scalar factors (`mul_mul_mul_mul_of_mul_eq`) reduces the claim to `BlockSwapCleared.prod_mul_sum_tmul_tprod` of `GeneralLinearResidualBlockSwapClearedFactorization`, applied with the scalars `den v s`, `num v s`, `denInf i s`, `numInf i s` and the hypotheses (hY), at the flat shifts with their membership proofs and the points `padicBlockSwapPoint v 0 g`, and (hZ), at the given `A i`. The result is `blockSwapFlatNormalizedSum` by definition.
