# The real normalization for split root groups

AGIKMS v3, §1.7, defines the multiplier of the unnormalized operator as the modified gamma factor divided by the Langlands constant. For the split root groups in $\Delta_1(w)$, the latter is a product of one extension constant for each reduced root. This module computes that quotient in the single-character case over the reals. Its inputs are the split wall spectra and their compatibility with the real ground field. It does not prove an identification of these spectra with the adjoint action for a particular parameter.

Write $a\in\mathbb R^\times$ for the scalar of the additive character and $c>0$ for the scale of real Haar measure. For complex characters use the trace character with scalar $a$ viewed in $\mathbb C^\times$ and the complex measure scale $c^2$. `ComplexBlocks.pinned_induction` proves

$$
 \gamma_A(z,\operatorname{Ind}_{W_{\mathbb C}}^{W_{\mathbb R}}X)
 = \lambda(\mathbb C/\mathbb R,\psi_a)^{\#X}\,\gamma_A(z,X)
$$

in the conventions of `GradedFactor.inverseArthur`. Here $\#X$ counts complex characters with multiplicity. The reciprocal entire denominators agree by `ComplexBlocks.direct_eq`. For the epsilon factors `ComplexBlocks.epsilon_eq` with `archimedeanProduct` gives exactly the power of `complexRealLambda`. This uses the original character, including its sign. Inverting the defining fraction and regrouping factors proves the identity directly at all complex arguments with Lean's totalized inversion. No nonvanishing assumption on an $L$-value is used.

`WallSpectrum.overReal` replaces each complex presentation by its real induction and uses the ground character and measure. `realWeyl` multiplies the extension constants given by the fields of the terms. `WallSpectrum.RealTrace` restricts the comparison to a single term of degree one coming from a real character with the ground data or a complex character with the indicated trace data. In the first case the constant is one. In the second the character list has length one, giving `RealTrace.pinned_eq` with exactly one induction constant.

`RootSpectrum.groundProduct` divides the product of the real modified gamma factors by the product of those constants over the inversion directions. `RealTrace.groundProduct_eq` applies the single-term equality on the crossed directions, separates the two finite products and cancels the product of units. The resulting function is `pinnedProduct 1`, the multiplier over the individual root fields with no further constant. This computation concerns the split steps of the reduction for Theorem 1.8.1. It does not cover multipliable unitary root groups.
