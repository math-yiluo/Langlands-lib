# Meromorphic entries under the exceptional translation

In the pattern of AGIKMS v3, Theorem 1.8.1(1) and Lemma 2.1.8, the positive chain is on the residual model. The same-Levi family for normalization is on the original one. `IntegralFamily.fromResidual_entry` transports the finite expansion of the unnormalized same-Levi entry between these models on the spectral line.

The final application to `fromResidual` uses one connected reductive group scheme, as required by `C.level.reductive`. In the full even orthogonal case \(w\) and \(\epsilon\) have determinant minus one. Using §2.3 for their residual product inside \(SO\) still requires transfer to the disconnected group. The preceding general translation of entries works within either ambient group.

`Conjugator.betweenTargets` translates the residual same-Levi output to the common Weyl target, applies the exact alignment, and uses inverse left translation for the original representative. The central discrepancy of the factorization is trivial. Writing the original representative as \(w\), evaluation at \(g\) therefore uses the residual entry at \((w\epsilon^{-1})^{-1}wg=\epsilon g\). This proves both the evaluation identity and compatibility with transport of the Weyl operator.

For a compact conjugator, translating the input preserves flatness. The evaluation identity shows the same for each pulled output section. Linearity preserves the expansion with the original entire coefficients and denominator. Finally equality of the residual inducing action with the transported action along the line allows this calculation on the integral family `fromResidual` itself. The resulting entry agrees with the pulled Weyl output at every regular parameter. The argument does not require a normalized value on the residual model.
