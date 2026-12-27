# Comparing split and ambient normalizations

The archimedean induction in stages for AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3, requires matching the spectral argument, the scalar in §1.7 and the measure. This module computes the correction for a real or complex split step when the ambient operator uses a prescribed measure and constant.

## Quotient measure

Let $\mu$ be the measure in the calculation and $\eta$ the one in the prescribed operator. Both satisfy `MeasureLaw`, are nonzero and finite on compact sets on the Borel integration domain. Their right invariance and the complementary representatives give a positive $q$ with $\mu=q\eta$ by `measure_eq_smul`. `WeylLift.quotientScale` selects such a scalar under these hypotheses. It has no specified behavior for unrelated measures. The theorem `quotientScale_eq` computes $q=\mu(V)/\eta(V)$ on any set $V$ with nonzero finite $\eta$-volume, by evaluating the measure equality. For a split wall the calculation measure is obtained by mapping additive Haar measure into the inner quotient and then across `quotientEquiv`. Both maps are measurable and preserve nonvanishing under pushforward.

## Spectral argument and correction

Write $H$ for `ambientAxis`, the image of the scaled inner wall vector and zero outer vector under the split-component equivalence. A refinement parameter $t=(x,y)$ evaluates on $H$ as $x$ on the inner vector. Conversely every imaginary $t$ decomposes into two imaginary parameters, by restriction to the two summands. `refinement_pinned` identifies the lifted multiplier with the singleton pinned product at $t(H)$ on the whole parameter space.

For the singleton block $b$, let $f$ be that pinned multiplier and $k$ a nonzero complex constant. If the prescribed operator uses $\eta$ and $kf$, the scalar by which it must be multiplied in the comparison is
$$b.\mathrm{grade}.\mathrm{ratioAt}(t(H))\,q/k.$$
Indeed, the calculation uses $\mu$ and $f=k^{-1}(kf)$. `IntegralComparison.change_scale` applies the [rescaling law](ArchimedeanWallComparison.md) in this direction. `SplitRadical.correction_eq` reduces the scalar to the grade ratio when $k$ is the ratio of the two volumes on one test set.

`real_wall_of_tests` and `complex_wall_of_tests` combine these facts with the [inner construction](ArchimedeanInnerWall.md) and the split comparison on the original full Jacquet cell. They use scales one and two respectively. They assume cuspidal Jacquet existence, the split and minimal cell data, the compact character law and the unnormalized tests on the inner group. Each conclusion concerns every ambient realization by the specified integral and multiplier. Existence of that ambient realization is separate.
