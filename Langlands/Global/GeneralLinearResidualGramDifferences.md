# Finite differences for an evaluated Gram form

Fix the height character \(\chi_s\). A kernel \(G\) satisfies `HasSeparatingShift` if for some displacement \(u\) and some scalar \(c\ne\chi_s(u)\), either translating its first argument by \(u\) multiplies it by \(\overline c\), or translating its second argument by \(u\) multiplies it by \(c\). The submodule `evaluatedGramSpan s A` adds the span of these kernels to `intervalGramSpan` with condition \(A\).

The construction follows by applying the difference \(v(y+u)-c v(y)\) to a family with Gram kernel \(G\). The induced linear map `gramDifference` kills a kernel with the indicated eigenrelation. It preserves every other such relation since translations commute. Independent translations preserve the interval span by absorbing the two height factors into the integrable coefficient, using their constant moduli on the chart. Subtraction and scalar multiplication therefore show that `gramDifference` preserves this span as well.

If \(\langle w,v(y)\rangle=\chi_s(y)\), rescale \(w\) by the conjugate of \((\chi_s(u)-c)^{-1}\) to evaluate the new family by the same character. `evaluation_of_separating_shifts` iterates the construction over a finite family of exceptional terms. Each step removes one, leaving the rest eligible for subsequent steps.

`of_mem_evaluatedGramSpan` writes the span contribution as a finite sum with scalar coefficients, then applies the finite difference argument. For the resulting family, `HasIntervalGramExpansion.bound`, `HasIntervalHeightBound.majorant` and `HasHeightShiftMajorant.of_pairing` give any property of \(s\) which follows from \(A\) at all permutations of the single-interval exponent. In particular, \(A=\mathrm{False}\) excludes an evaluation at \(s\).
