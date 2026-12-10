# The constant-coefficient quadratic test operator in a moving basis

For a nondegenerate real bilinear form \(B\), `bilinFormLaplacianTestCLM` composes constant directional derivatives in a basis and its left \(B\)-dual and sums the resulting test operators. Symmetry of the Hessian of a smooth test identifies the pointwise result with `bilinFormLaplacian`.

Suppose that at each point of the open domain a linear automorphism preserving \(B\) sends the dual basis to \(V_i\) and the original basis to \(W_i\), and that these fields are smooth there. Let \(D_V^*\) denote the divergence-corrected test derivative for a vector field \(V\). The moving basis formula for the quadratic test operator is
\[
\sum_i D_{W_i}^* D_{V_i}^* - D_C^*,
\qquad C=\sum_i dW_i(V_i).
\]
The chain rule gives the Hessian term and the derivative in \(C\) when the untransposed derivatives are composed. The Hessian contraction is basis independent, and integration by parts transfers the resulting formula to tests in the opposite composition order. Pairing the difference of the two test expressions with itself proves equality.
