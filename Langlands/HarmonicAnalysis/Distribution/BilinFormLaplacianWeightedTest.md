# Multiplication by a weight in the quadratic test operator

Let \(B\) be a symmetric nondegenerate real bilinear form, and let \(\Box\) be its quadratic test operator. Suppose \(\delta\) is a smooth weight and \(W\) is a smooth vector field on the open test domain with \(d\delta_x(u)=\delta(x)B(W(x),u)/2\). If \(M_\delta\) multiplies the test by the weight and \(D_W^t f=-Wf-f\,\operatorname{div}W\), then `bilinFormLaplacianTestCLM_weighted` gives
\[
M_\delta\Box f=(\Box+D_W^t)(M_\delta f)+f\Box\delta .
\]

In the finite basis \(b_i\) and its \(B\)-dual \(d_i\), the hypothesis gives \(\delta b_i^*(W)=2D_{d_i}\delta\). The formula for the divergence-corrected derivative in basis coordinates then gives \(-2\sum_i D_{b_i}(fD_{d_i}\delta)\). Applying the second derivative product rule to \(\Box(\delta f)\) cancels the mixed contractions, using the expansions of \(W\) in the two dual bases.

On the nonzero locus of \(\delta\), `bilinFormLaplacianWeightPotential` is \(q=(\Box\delta)/\delta\). The continuous linear map identity is \(M_\delta(\Box-M_q)=(\Box+D_W^t)M_\delta\). Precomposing a distribution with these test operators gives the corresponding action on the weighted distribution.
