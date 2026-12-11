# The quadratic action on an affine real adjoint slice factor

On the invertible transverse locus of an affine centralizer slice, `realAdjointCentralizerRadialTestCLM` is the transpose of the quadratic radial operator. It is the quadratic test operator of the restricted form plus the negative divergence-corrected derivative in the drift field. The latter is evaluated at the translated point \(s+z\) in the centralizer.

The theorem `eval_realAdjointCentralizerSliceFactor_radialTest` assumes that the normalized chart distribution factors through integration in the orbit coordinates. Multiply a slice test \(f(z)\) by a fixed orbit test \(\chi(q)\) of integral one. Its chart evaluation is then the slice distribution applied to \(f\). The derivative in a vertical field \(W(z)\) commutes with the product construction. The chain rule gives the derivative of \(f\) times \(\chi\), and the trace of the vertical field derivative is the divergence of \(W\) in the slice variable. Two vertical constant derivatives give the corresponding quadratic identity.

The normalized quadratic transport formula therefore sends the ambient quadratic test evaluation on this product to the slice distribution applied to the transposed radial operator. The ambient basis may be chosen arbitrarily by basis independence of the contracted Hessian.
