# A strict exponent bound from two Gram estimates

For a slot $k$ and real $p$, write $u_t=-pt e_k$. `gramFirstBounded` consists of kernels $G$ with $G(u_t,z)$ bounded over $t\ge 0$ for each fixed $z$. `gramWallBound` intersects this submodule with `gramGrowth k p 1`, which bounds $G(y+u_t,z+u_t)$ by a constant depending on $y,z$ times $e^t$. Both conditions persist under translation of the second argument.

`strict_of_gramWallBound` assumes $G(y,z)=\langle v(y),v(z)\rangle$ in a complex Hilbert space and $\langle w,v(y)\rangle=\exp(-\sum_i s_i y_i)$. It proves $p\operatorname{Re}s_k<1/2$. Indeed, the vectors $V(t)=e^{-|t|/2}v(u_{|t|})$ have bounded norm by the diagonal estimate. Against any fixed $V(r)$ the inner products decay at least as fast as $e^{-|t|/2}$ by the first estimate. The lemmas `HasDecayingGramRay.of_bound` and `HasDecayingGramRay.weak` give weak convergence to zero as $t\to+\infty$. The absolute value against $w$ at positive $t$ is $\exp((p\operatorname{Re}s_k-1/2)t)$, which gives the strict bound.

`DatumGramContour.groupedEntry_wallBound` checks the estimates for a grouped plane integral with polynomially bounded coefficients, smooth compactly supported test and real slots $x$ satisfying $px_k\le 0$ and $p(x_k-x_i)\le 1$ for all $i$. The common first height factor has modulus at most one. For simultaneous translation, `groupedEntry_growth` applies to every Weyl term.

For a packet evaluation with exactly one matched pair $(j,h)$, `HasDatumPacketEvaluation.sole_pair_endpoint` gives $p\operatorname{Re}s_k=1/2$ at any `IsInteriorWallEnd j h k p`. Apply `matched_bound` to the indicator of the prefix through $j$, with both signs at the respective endpoints. The unit difference forces equality in both inequalities.
