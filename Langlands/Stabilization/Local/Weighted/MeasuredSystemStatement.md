# The measured limit with a system of functions

`MeasuredSystemLaws` gives the comparison and quantitative limit of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.9(4)–(6), pp. 210–212, for compatible measured intervals. The ordinary analytic input comes through the hypotheses of II.1.7(12), pp. 199–203, in the form described in `MeasuredSystem`.

For every point $p$ and every inducing index $m$, the normalized constant term sends the measured point distribution by duality into the geometric subspace at $m$. In particular all induced terms in `comparison` are evaluated on geometric distributions. For the scaled product $r$ and translated invariant levels $J$ the sum

$$\sum_L r_M^L(p,t,B)J(t,L)$$

converges along the common ambient general-position filter at one to the linear functional `comparison` evaluated on the test class. The statement also identifies the defined `correctedLimit` with this value. A single $s>0$ works for every point and every test class. For each such pair there is $C>0$ bounding the norm of the difference by $C d_p(t)^s$ eventually, where $d_p$ is the scale of the bottom chart. No invariant error estimate for the induced or scaled integrals is assumed in `Compatible`.
