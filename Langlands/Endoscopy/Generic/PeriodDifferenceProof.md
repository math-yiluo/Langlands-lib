# Proof by translating the left coefficient

`Langlands.Endoscopy.Generic.periodDifference` proves [the finite-difference criterion](PeriodDifference.md). Put $D_a=L_a\circ R_a(u)-bL_a$. The coefficient $Q_a(x,v)=D_a(R_a(x)v)=F_a(ux,v)-bF_a(x,v)$ is integrable by hypothesis. We apply [the cutoff-period theorem](PacketPeriodProof.md) to these new functionals.

For a fixed cutoff the integral gives a continuous linear form on the Hilbert space. For additivity, `integrable_cutoffPeriod_integrand` gives integrability on the compact support. Joint continuity and this common support give continuity of the parametric integral. Pull the form back to the smooth vectors by evaluation at the empty derivative word. For each smooth $v$, the seminorms given by the absolute values of these forms are bounded by $\int_U |Q_a(x,v)|\,dx$, since the cutoff has norm at most one and $\chi$ is unitary. Barrelledness makes their pointwise supremum continuous. The seminorm description of the derivative topology gives a bound by a constant times a finite sum of norms of word derivatives, uniform in the cutoff index.

Both $c_n(x)$ and $c_n(xt^{-1})$ tend pointwise to one for any fixed $t\in U$. Dominated convergence with majorant $|Q_a(x,v)|$ gives the same limit $\int_U \chi(x)^{-1} Q_a(x,v)\,dx$ for both periods of $Q_a$. Their difference therefore tends to zero.

Write $B_a(c,v)$ for the period with $D_a$. Left Haar invariance and the character law give

$$
 B_a(c,v)=\chi(u) A_a(c(u^{-1}\cdot),v)-b A_a(c,v).
$$

Now use only the vectors $v_a$ witnessing nonvanishing of the original packet sum. The absolute value of the change from $A_a(c_n,v_a)$ to $A_a(c_n(u^{-1}\cdot),v_a)$ is bounded by the assumed error integral. If the packet sum of $B_a(c_n,v_a)$ tended to zero, subtracting the finite sum of changes multiplied by $\chi(u)$ and dividing by $\chi(u)-b$ would force the original sum to tend to zero as well. Since $\chi(u) \ne b$, this contradiction proves nonvanishing in the sense required by `packetPeriod` and hence existence of a generic member.
