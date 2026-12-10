# The archimedean block-swap integral after clearing local normalizations

This module restates the joint factorization `blockSwapArchimedeanIntegral_eq_sum` of the module `CuspidalPairEisensteinJointFactorization` after each local intertwining operator has been replaced by a normalized vector, up to scalars. In the global normalization of the block-swap constant term (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989): the normalization is defined in §I.1, p. 607, and used in the proof of Lemma III.1), each local unnormalized intertwining operator is a quotient `num/den` of scalars times a normalized operator. The theorem below clears all these denominators at once, so that the archimedean block-swap integral becomes a product of scalars times a sum of joint transports of normalized vectors.

## Definition

- `blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ Y Z`: for vectors `Y j v` in the finite pair spaces `PairSpace D Dd v` and `K`-finite vectors `Z j i` of the swapped induced representations at the infinite places (at the permuted parameter of `placeParameter r t s`), the sum over `j` of the joint transports, for the permuted joint realization `jointPermuted swapBlocks (cuspidalJointRealization e₀ e₁)`, of `Λ j (⊗_v Y j v) ⊗ (⊗_i Z j i)` at the archimedean components of `g`.

## Results

- `BlockSwapCleared.prod_mul_sum_tmul_tprod`: let `T` be a linear map from `P ⊗ (⨂_k M' k)` to functions on `G`, and `Λ j` linear maps from `⨂_i M i` to `P`. Suppose `a i • x j i = b i • y j i` and `a' k • x' j k = b' k • y' j k` for all `j`, `i` and `k`. Then `(∏ a)(∏ a')` times `∑_j T (Λ j (⊗ x j) ⊗ (⊗ x' j)) g` equals `(∏ b)(∏ b')` times the same sum for `y` and `y'`.
- `BlockSwapCleared.mul_mul_mul_of_mul_eq`: from `p * x = y`, `p * (c * (k * x)) = c * (k * y)`.
- `CuspidalPairEisenstein.blockSwapArchimedeanIntegral_cleared` (**cleared factorization**). Assume the hypotheses of `blockSwapArchimedeanIntegral_eq_sum`: block models of the archimedean components, the local expansion `hloc` of the twisted cusp form, integrability, slot integrability, and the archimedean intertwining integrals `A i`. Suppose moreover the following.
  - At each place `v` of the finite set `S`, `den v` times the value of Shahidi's operator applied to `f' j v`, at the point `padicBlockSwapPoint v 0 g` and read in `PairSpace D Dd v` through `pairFlip`, is `num v • Y j v`.
  - At each infinite place `i`, `denInf i` times the open-cell form `openCellIntertwining (A i)` of `f_inf j i` is `numInf i • Z j i`.

  Then `(∏_v den v)(∏_i denInf i)` times `blockSwapArchimedeanIntegral r t S φ s g` equals the product of the following factors:
  - the archimedean cell constant `jointCellFactor r t μ`;
  - the product over `v ∈ S` of the determinant characters at `padicBlockSwapPoint v 0 g` and the measure ratios `padicBlockSwapMeasureRatio v (μS v)`;
  - `(∏_v num v)(∏_i numInf i)`;
  - the normalized joint sum `blockSwapNormalizedJointSum e₀ e₁ D Dd S s g Λ Y Z`.

## Proof

The factorization `blockSwapArchimedeanIntegral_eq_sum` writes the integral as the cell constant times the product over `S` times the sum over `j` of joint transports of `Λ j (⊗_v x j v) ⊗ (⊗_i x' j i)`, where `x j v` are the values of Shahidi's operators and `x' j i` the open-cell forms of `A i`. Multiplying by the denominators and moving them past the two scalar factors (`mul_mul_mul_of_mul_eq`) reduces the claim to `prod_mul_sum_tmul_tprod`. That lemma pulls the scalars inside the tensors by multilinearity of `tprod` (`MultilinearMap.map_smul_univ`) and linearity of `Λ j` and `T`, and then rewrites each factor with the hypotheses.
