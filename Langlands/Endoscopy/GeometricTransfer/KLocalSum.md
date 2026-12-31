# Finite sums of measured geometric transfers

The map of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.5.7, pp. 134–135, is a transpose with a finite direct sum on the distribution side. This module identifies the local transpose in `KLocal` with the sum of the geometric transfers of `KTranspose`. All the identities use the coefficient models and the matching and support data of `KDiagram.Fibers` and `Fibers.Matching`. They do not require an image theorem.

For each elliptic index $e$, `Fibers.individual` maps the stable distribution space on the specified set $U_{\mathrm{top}(e)}$, tensored with the dual Haar line downstairs, into the geometric space over the support $O$ of `Z.Fibers s O` with the dual common Haar line. `transferGeom_sum` proves
$$
T(d) = \sum_e T_e(d_e).
$$
Indeed, `JetModel.Distributions.transpose_pi` transports the transpose to the continuous dual of the coefficient space. A tuple of functionals acts by summing its coordinate evaluations. Pulling back along a tuple of maps thus adds the individual pullbacks, which `transpose_component` identifies with the measured transfers via `KOrbital.transpose_jetTransfer`.

`sourcePair` and `stablePair` use the invariant and stable evaluation maps with the measure factors contracted. `individual_eval` evaluates a single local transpose on the image of a test function. Passing to measured tests by `KDiagram.measuredTests_apply` and using linearity in the distribution gives `transferGeom_pairing`
$$
\langle T(d),x\rangle = \sum_e \langle d_e, (\mathrm{measuredTests}(L)x)_e\rangle .
$$
Thus the surjectivity and kernel criteria of `KLocal` apply to this sum with the same support and measure conventions.
