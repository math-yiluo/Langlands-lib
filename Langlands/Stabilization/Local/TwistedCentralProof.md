# Central integration on auxiliary tests

`twistedCentral` proves `TwistedCentralStatement`. First apply induction
on the ambient Levi to the compact point recursion. The leading term
transforms by the point hypothesis. For each lower image choose a
representative, translate it by the same central element and apply
induction. This proves covariance of the compact integral.

For fixed \(p\), central translation of \(p\) changes the ambient height
by an additive homomorphism of the central variable. Each nonempty
fibre is a translate of its kernel, hence compact by the kernel
hypothesis. A compact upstairs test meets only finitely many heights
because its height function is locally constant. The point multiplier
identity applied to the indicator of one height reduces evaluation
to the corresponding cut of the test.

Covariance expresses the central orbit of a value as evaluation of
translated tests by a fixed distribution. The local constancy theorem
`Distribution.isLocallyConstant_eval_leftTranslate` gives continuity.
The preceding facts verify `CentralAverage.HeightControl`. The central
average theorem gives convergence, descent through the projection,
and the inverse character law.

Finally take the image downstairs of the compact set given by
`twistedRecursion` for a lift of the auxiliary test. Projection kills
central translations and intertwines twisted conjugation. If the
projected point lies outside the conjugates of the image, the
integrand is zero everywhere. This proves the support assertion.
Surjectivity of the projection gives uniqueness already from the
integral formula.
