# The root sum on a ray and the normalization of a trace axis

The reduction of AGIKMS v3, §§2.1–2.3, moves the arguments of the normalizing factors of §1.7 through successive Weyl lifts. This module gives a sufficient geometric condition for the axis transport used in [ArchimedeanRayTransport](ArchimedeanRayTransport.md). The constant two is the normalization corresponding to a change of the half-sum from one to minus one along a split step. Verification of this normalization is separate from the uniqueness argument.

For a parabolic pair $S$ and an oriented direction $\alpha$, define the linear form
$$s_\alpha=\sum_{\beta\text{ a root of }S,\ \mathrm{rootRay}(\beta)=\alpha}
  (\dim_{\mathbb R}\mathfrak g_\beta)\,\beta.$$
`rayRoots` is the finite set in this sum. `raySum` includes every positive multiple that is a root, including distinct proportional roots. A lift $a:S\to P$ has split equivalence $A$ from the split part of $P$ to that of $S$. Root spaces are conjugate under the representative, so dimensions agree. Reindexing via $\beta\mapsto\beta\circ A^{-1}$ gives `raySum_split`,
$$s^P_\alpha(X)=s^S_{\mathrm{mapDirection}(A,\alpha)}(AX)$$
for every root direction of $P$.

Suppose another lift $b:S\to Q$ with split equivalence $B$ gives the chamber obtained by crossing $\alpha$ from that of $a$, with $\alpha$ initially positive. Then `raySum_cross` gives
$$s^S_\alpha(X)=\rho_P(A^{-1}X)-\rho_Q(B^{-1}X).$$
Indeed, `rho_sub_eq_sum_inversions` for the inverse ratio writes the difference as a sum over roots of $P$ inverted by the ratio. Their images lie on the unique direction lost in the crossing. Conversely, every root on that ray pulls back to a positive root with negative final value. The bijection preserves both dimension and evaluation.

`RootSpectrum.NormalizedAxes` requires $s^S_\alpha(H_\alpha)=2$ for every oriented root direction. In the presence of `TraceAxes`, the axis is trace-dual to $c\alpha$ for some $c\ne0$. Two such axes with coefficients $c,d$ satisfy $dH=cH'$ by uniqueness of trace duals. Applying the normalized sum gives $2d=2c$, hence $H=H'$. For a self-lift, `NormalizedAxes.transport` uses `traceDual_split` to put the transported axis on the target trace-dual line, then uses `raySum_split` to fix its scale. Consequently `stable_of_normalized` yields `StableAt` for a compact self-lift fixing the parameter and satisfying `GradedTransport`, assuming both axis conditions. This final stability criterion itself requires no restriction on the real part of the parameter.
