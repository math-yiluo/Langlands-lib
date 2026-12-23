# Whittaker identities from accumulating regular values

This is a conditional nonarchimedean reduction for AGIKMS v3, Theorem 1.8.1(1), §§2.1–2.3. It uses the regular product in `StandardRegular` together with the local coefficient and scalar product calculations. It treats the ordinary Whittaker identity and the translated identity in the exceptional even orthogonal branch.

## Regular chains

A `RegularChain` is indexed by the actual operator and the two functionals of a segment. The empty case uses the integral and Jacquet data of a parabolic conjugator. The single case requires `MaximalInput`, namely reduction in stages or a compact test. At a longer step one chooses the position and block data, a simultaneous continuation, a regular parameter, an equivalence of inducing representations and the middle functional. The chain for the first factor and `MaximalInput` for the last factor use this same functional. The last target functional is pulled back along the correction for the chosen lift. The resulting segment uses the single outer operator.

The step coefficient follows from `ContinuedStep.total_eq_comp` and the two factor coefficients. Induction adds one new inversion at a time, so the coefficient is the product over the inversion set, in any enumeration without repetition. The steps share the scalar Haar measure. Each step may have its own middle Levi and regular parameter. The indexing requires the successive operators to match.

## Specialization and translation

`RegularValues` requires such chains with the self-dual scalar measure and the specified Shahidi grades at points of the complex line accumulating at the chosen start. This is a hypothesis on the actual line. Density in the ambient character space alone would not imply it. `RegularValues.coefficient` uses grade matching to obtain the equation with the table of ground-field coefficients at accumulating points.

For each flat section, `Lift.LineEvaluations.whittaker_of_frequently` uses the identity principle for meromorphic germs to obtain equality in a punctured neighborhood. It continues the identity to zero and takes the limit of the product of the coefficient and the normalizer. The prescribed continuity of the normalized evaluation and the analytic source give the equality at zero. Flat lifts give the identity on all sections.

`RegularValues.whittaker` applies this argument with the decomposition of the Arthur line, transport of the Euler factors, grade matching and punctured inverse-scalar normalization. `RegularValues.exceptional` first compares the two normalizing scalars using the root permutation and the three local-factor equalities. It specializes on the residual model and then uses `Conjugator.target_translate` at zero. This puts the actual left translation by the exceptional representative on the source side. The argument needs no flatness assertion for the translated family. The existence of the specified line evaluations and accumulating chains, including their maximal inputs, remains an explicit assumption of these implications.
