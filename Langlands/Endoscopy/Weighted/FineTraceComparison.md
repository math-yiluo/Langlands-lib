# Centre indices in the refined trace comparison

This is the scalar calculation behind the averaging argument in the proof of Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, Theorem 15.18 (global weighted fundamental lemma). It is derived here for abstract subgroups and complex numbers. The two point-count formulas remain hypotheses.

Write $M\leq M'$ for the two Levi centres of a full lift datum. `TraceCenters` supplies $U\leq M$, $V\leq M'$ and a common group $W\geq M'$ in which both $U$ and $V$ have finite index. The intended subgroups $U,V$ are the fixed points of the respective connected centres. Put
$$m=[M:U],\quad m'=[M':V],\quad t=[W:U],\quad t'=[W:V].$$
Computing the two indices in $W$ through $M'$ gives $tm'=m[M':M]t'$. The tower formula also implies $m\ne0$. Thus `TraceCenters.ratio` gives $m^{-1}m'/t'=[M':M]/t$. The argument requires no inclusion between $U$ and $V$.

Choose a refinement $R$ as in `FineEllipticLifts`. For a fine parameter $s$ above $q$, let $a_q$ be the index of the refining subgroup in the induced ambient centre. Given a complex value $J$, a function $S$ on the finite type of elliptic lifts, and traces $\tau_s$, suppose that
$$\frac{c\alpha}{t}J=m^{-1}\sum_{s=(q,x)}\beta_q\tau_s,
\qquad \tau_s=\frac{c\gamma_qm'}{t'a_q}S(q),$$
where $c,\alpha$ are nonzero and $\beta_q\gamma_q=\alpha$. In the motivating application these last scalars account for powers of the residue cardinality.

`Refinement.comparison` multiplies the desired identity by $c\alpha/t$, rewrites the elliptic expansion by the refined sum formula, and distributes all scalars over the sums. For each fine parameter the stable formula and the ratio calculation identify the two summands. Cancellation proves $J=D.\mathrm{expand}(S)$.
