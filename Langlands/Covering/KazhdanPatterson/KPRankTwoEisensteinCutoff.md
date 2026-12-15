# Eisenstein pairing on a compact cutoff

`eisensteinPair` is the scaled product of two convolved Eisenstein coefficients on the canonical quotient times the relative spectral line. In `CutoffExpansion`, the inducing basis, representative forms, continuations and scale are as in `LineExpansion`. For any two compactly supported continuous tests and any compact cutoff $D$ it gives

$$
\operatorname{continuousDiagonal}(f,g,D)
  = \sum_j \int \left(\int_D q_j(y,x)\,d\mu(y)\right)\frac{d\sigma(x)}{2},
$$

where $q_j$ is `eisensteinPair`, $\mu$ is the canonical measure, and $\sigma$ is `spectralMeasure 1`. Each term is integrable on the product of the cutoff and line. The sum of the product integrals of the norms is finite.

`continuous_quotientCoefficient` proves joint continuity. The relative imaginary parameter annihilates the ambient split centre, giving invariance by `eisensteinContinuation_relative_splitCentreInvariant`. Combine this with `eisensteinContinuation_leftRationalInvariant` to get invariance under the full quotient subgroup. Joint continuity on the group follows from `continuous_eisensteinContinuation_imaginary` in full coordinates, restriction by a linear map, and integration against a fixed compactly supported test. Invariance survives this convolution, so `LeftCosetSpace.continuous_out_prod'` descends continuity to the quotient.

`cutoffExpansion` deduces the formula from `LineExpansion` under the radical, positive matrix size, closed embedding and maximal compact hypotheses. The two self-pairings have nonnegative real summands. Their set integrals over measurable subsets of the cutoff equal the corresponding projected row integrals. These are integrals of continuous functions on a compact set by `continuous_canonicalRow` and continuity of orthogonal projection, as used in `projected_integrals`. Thus both self-pairings satisfy `DiagonalControl`. The scalar bound $|a\overline b|\le |a|^2+|b|^2$ survives the common scaling. Applying `diagonal_interchange` gives absolute convergence and the claimed order of integration.
