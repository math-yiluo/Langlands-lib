# Identifying the action by one detecting GL test

`mixedLeviAction` proves `MixedLeviActionStatement`. The product calculation is a generalization of the one in AGIKMS, arXiv:2410.13504v3, Lemma 6.3.1, pp. 106–107. It is used here for the inducing side of Appendix D.2, pp. 181–182, with the extension convention of §§1.7 and 1.10, pp. 24 and 29–30.

## Comparing extensions

`ProperInduction.smaller` and `gl_smaller` give both degree bounds. The GL tensor is irreducible by finite tensor irreducibility and admissible Schur on each factor. The same method with two factors gives irreducibility of the inducing tensor. Evaluating the equivariance of the inverse-pullback equivalence at the image of a group element gives the forward intertwining identity. Restrict it to the GL axis for one occurrence. The residual factor now has trivial action and is nonzero, so `TensorMultiplicity.nonempty_equiv_of_tensor_trivial` cancels it. This gives an extension for the entire GL tensor.

Fix a GL extension \(U\). For residual class \(c\), the map \(F=U\otimes\pi_c(\varepsilon)\) has the same intertwining identity as the given extension \(E_c\), by checking pure tensors. Admissible Schur applied to \(F^{-1}E_c\) gives \(E_c=z_c F\). Choice assembles these scalars over the support.

## Recovering the scalars

In even orthogonal type, commute the determinant equivalence through the given extensions and substitute the scalar formulas. The residual factor at \(\varepsilon\) contributes the parity character of the component of \(s\). Apply the resulting equality to a nonzero vector and cancel the image under an invertible tensor map. This proves the covariance of the scalars under the determinant permutation.

By `twisted_tensor` the trace on a product test factors. By `twisted_translate` the residual factor, tested on the translate by \(\varepsilon^{-1}\), is the ordinary character. Factoring the GL distribution out of the sum gives

\[
 \Phi(f)\, d^{-1}\sum_j \langle s_{\rm Arthur},j\rangle
    z_{c(j)}\Theta_{c(j)}(h),
\]

where \(d\) is the residual component index. At the detecting GL test, evaluate the matching sum using smaller ECR2 for one tensor and the supplied tensor relation at other lengths. Cancel the nonzero GL value. `full_character` uses the covariance to extend the supported equality to all residual tests. Substitution in the factorization gives the unrestricted product formula for every GL test.

For a fixed occurrence, the weight of its class is the cardinality of its fibre since the Arthur element is zero. It is positive. The full character separation lemma `recover` therefore gives the common sign whenever the signs at \(s\) agree on that fibre. This identifies the extension itself. The formula for the self-intertwiner follows by evaluating the extension on the normalized section, in the order of §1.7.

## Functional invariance

With one tensor argument fixed, the inducing functional gives a GL form or a residual form. The former is fixed by hypothesis. For the latter, a nonzero form in the identity branch has trivial sign by the generic hypothesis. The outer branch uses `outerPairing` with smaller ECR2 and the given detection and occurrence hypotheses. In both cases the sign times the residual action fixes the form. Applying the two slice identities to a pure tensor and using tensor extensionality proves the assertion for every inducing form. This last step concerns the inducing space and requires no assertion about the multiplicity of a generic summand after induction.
