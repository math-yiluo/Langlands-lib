# Central comparison for genuine and auxiliary real elliptic transfer

Let \(S\) be any set of regular points of the norm-one ellipse and
\(z_0\) a point with imaginary coordinate zero. Use a non-norm
representative \(u\) and regular quotient measures compatible with
the group Haar measure and the chosen torus measure. Use the real
additive character parameter \(a\), pinning scale \(t\), and write
\(C=\mathrm{Cone.factor}(\mu,dt,\mathrm{realLambda}(a),t)\).

`rootRows` pairs the sum `rootOrbitSum` on group tests with genuine
evaluation at each chosen lift. `auxiliaryRows` pairs
`auxiliaryOrbitSum` with evaluation on the induced torus. For the
auxiliary comparison, \(\rho\) is smooth, \(\chi\) satisfies `IsChi`,
the torus parameter obeys
\(\mathrm{rootParameter}(\chi)(y)\theta(\mathrm{hilbertMap}(y))=1\),
and the \(a\)-datum for the positive root is \(2\eta s\), where
\(\eta^2=d\) and \(s\in\mathbb R^\times\) is arbitrary.
Both presentations scale the pinned upper root vector by the same \(t\).

For regular lifts projecting to the specified elements and an endpoint
lift \(b\) over \(z_0\), `rootRows_iff` and `auxiliaryRows_iff`
characterize exact simultaneous interpolation on every finite list of
group and target tests. If the source functional has coefficients
\((p,m)\) on the positive and negative cone integrals and the target is
\(c\) times evaluation at \(b\), the conditions are

\[
 (p,m)=(c\,w(b) C,-c\,w(b) C),\qquad
 c=0\ \text{or}\ z_0\in\overline S .
\]

Here \(w\) is `liftSign` on the root cover and \(\rho\) on the
quadratic units. `comparison_iff` uses lifts in the fibre product.
Writing \(b=(y,q)\) there, the genuine interpolation holds exactly when
the auxiliary interpolation holds with the **same** target weight \(c\)
and both source coefficients multiplied by
\(M=\mathrm{auxiliaryMu}(\rho)(b)\).

## Derivation

Apply the two transfer characterizations in `RealComparison` to the
actual transferred group test. `realGenuineTestsEquiv_apply` and
`realAuxiliaryTestsEquiv_apply` express the geometric sums by ordinary
transfer multiplied by the respective lift weights. `testTransfer_regular`
identifies the ordinary regular rows. This verifies the hypotheses of
`Presentation.lifted_iff` in each case. Finally
\(\mathrm{liftSign}(q)M=\rho(y)\) by `liftSign_sq`, and \(M\) is a
unit. Substitution and cancellation prove the two-way comparison.
This argument uses the geometric transfer formulas and requires no
choice of continuous sections.
