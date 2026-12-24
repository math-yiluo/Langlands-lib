# From the original face integrals to the modified integral

`FaceComparisonStatement` gives the integrated comparison in the proof of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue I*,
II.1.5, pp. 194–195, while keeping every term on the ambient quotient
$M_\gamma(\mathbb R)\backslash G(\mathbb R)$. The empty set of positive
roots represents the full group. Its face integral is Arthur's original
perturbation sum. The modified perturbation sum is
$$
\sum_Q c'_Q(H) F_Q(H),
$$
where $F_Q$ is `RealJData.arthurFaceIntegral` with the original correction
inside the face, and $c'_Q$ is the prime value of the comparison family.
Both equalities hold eventually along `regularApproach`.

The hypotheses specify compatible heights, the coroot lines, the
indivisible root decompositions, and eventual absolute integrability of the
individual Levi and face densities. If every $F_Q$ tends to $J_Q$, both
perturbation sums converge. The original value is $J_{\varnothing}$ and
the modified value is the corresponding sum of the $J_Q$ with the
comparison coefficients evaluated using the residual base at zero.

The assertion isolates the passage between the two normalizations. It
leaves convergence of the original face integrals, and their identification
with integrals of parabolic constant terms, as separate analytic questions.
