# Integration by parts for the divergence-corrected test operator

Let \(V\) be a smooth vector field on an open subset of a finite-dimensional real normed vector space. In a constant basis \(b_i\) write \(V=\sum_i V_i b_i\). For a real smooth compactly supported test \(f\), the divergence-corrected operator equals \(-\sum_i \partial_{b_i}(fV_i)\). The proof computes the divergence as the trace of the derivative in this basis and applies the product rule to each coordinate.

For any constant Haar density and tests \(f,g\) in the open set, `integral_vectorFieldDivergenceTest_mul` pairs that divergence-corrected operator on \(f\) with the operator \(Vg\) on \(g\). It applies integration by parts in each constant direction to the test \(fV_i\) and sums. The local smooth multipliers keep their products supported in the same open set.
