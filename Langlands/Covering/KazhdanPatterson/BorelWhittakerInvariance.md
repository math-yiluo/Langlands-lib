# Whittaker transformation under a compatible Borel lift

Let \(l\) be a lift of the adelic upper unitriangular group compatible with the block lifts, and let \(\psi\) be a continuous additive character trivial on the field. For a function \(\phi\) invariant under the rational upper unitriangular group through \(l\), `borelWhittakerCoefficient_lift_mul` proves
\[
 W_\phi(l(x)g)=\psi\left(\sum_i x_{i,i+1}\right) W_\phi(g).
\]
Here \(W\) is the iterated block average of `KPThetaWhittakerStatement`. No continuity of \(\phi\) is required.

The proof uses the circle extension of `BorelWhittakerComparison`. By `blockUnipotentAverage_whittakerTwist` and induction, the constant term on the product cover of \((g,z)\mapsto\phi(g)z^{-1}\) is \(W_\phi(g)z^{-1}\). This is `borelConstantTerm_whittakerTwist`. The lift paired with the simple root character \(\chi\) is compatible by the formula for the sum of the simple root entries of a block unipotent. The twist is invariant on the rational subgroup. Apply `borelConstantTerm_mul_of_rational` at \((g,\chi(x)^{-1})\) to obtain the displayed identity.
