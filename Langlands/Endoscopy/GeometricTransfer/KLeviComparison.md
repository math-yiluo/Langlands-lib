# Normalized comparison in a twisted archimedean parabolic chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.1, p. 56, compare regular orbital values on constant terms with a common stabilizer measure. This module derives the comparison from `Transfer.Archimedean.ParabolicOrbitStatement`, taken as a hypothesis, for the test integral and character convention of `Transfer.Archimedean.ParabolicChart.constant`. In this convention one integrates the right radical coordinate and weights by the character on the compact factor, with the positive square root of the modulus outside. This is a comparison of normalized orbital values. It does not assert pointwise equality with the commutator expression for test functions printed on p. 56.

`ArchLevi` identifies the chart inclusions with an algebraic `LeviEmbedding`. At regular points $p,q$ related by $j(p)=q$, `stabilizer` restricts the group inclusion to an isomorphism of full stabilizers. Surjectivity follows from `LeviEmbedding.centralizer_map`. For continuity of the inverse, pair it with the identity in the radical and compose with the closed product embedding. The composite is right multiplication by the chosen origin on the ambient stabilizer.

`Compatible` requires Iwasawa measures, the restricted twisting character and its triviality on the unipotent radical. `Common` requires that the stabilizer isomorphism preserve the given measures and that the radical change of variables have Jacobian $a$ with

$$d_G(q)=d_M(p)\,\mathrm{root}(p)\,a,$$

where each $d$ is `targetRoot`, the square root of the absolute moving determinant. These are hypotheses on the chart and the points. The rational component indices $n_G,n_M$ coincide by `LeviEmbedding.index_eq`. Multiplying the formula by this common index gives `Common.comparison` in the `OrbitComparison` format with scalars $d_G n_G$ and $d_M n_M$.

For convergent orbital integrals and a pair of smooth compactly supported tests related by the chart constant term, `Common.evaluation` applies the parabolic orbital formula with these scalars. This gives equality in the normalization of `ArchIntegrals.source`, where the component index converts full stabilizer integration to neutral stabilizer integration.
