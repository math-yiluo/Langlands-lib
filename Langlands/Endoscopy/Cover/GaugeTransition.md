# Evaluating the transition between gauges

`GaugeTransition` verifies the transition normalization of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.8.1. Assume there is a comparison $e_p$ in each gauge. The transition $e_r^{-1}e_p$ automatically preserves the central signs and the projection.

Take the bounded pair $b$ with cochain lifting $s_{r/p}$ given by `exists_boundedGaugeChange`. If $c$ lies above $t_r$, then $cb$ lies above $t_p$ because both cocycles have square one. Factor the same χ-datum at $r$ using $c$ and at $p$ using $cb$. By the change formula of `ParameterFormulas` the two parameters differ by the gauge cochain and a boundary. Cancelling the common factors shows that the ordinary twists differ by a boundary, with conjugating element lifted through the inverse of `restrictDualEquiv`. Thus the ordinary characters agree by `IsOrdinaryTorusLLC`. This proves `equal_twists`.

At a universal point $u=(s,\lambda)$, the two evaluations consequently differ by the factor $\lambda(b)$, which is a sign since $b^2=1$. The projection and one genuine character distinguish points of the signed cover, so `isGaugeTransition` identifies the image of $j_p(u)$ with $\lambda(b)j_r(u)$ in the target pushout.
