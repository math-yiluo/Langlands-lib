# Clearing the two standard operators on each simultaneous return eigenspace

`chamberClearing` proves `ChamberClearingStatement` by applying
`returnSplitting`. Fix one of the resulting nonzero idempotents $T$.
Write $J_P,O_P$ for the two standard operators and $B_P=O_P J_P$.
Then $B_P(s)T=b_P(s)T$, and $T$ commutes with the mixed returns
$O_P(s)J_P(t)$ on the common regular set $S$.

`returnRatio` gives the constant base scalar and polynomial quotients
for adjacent ratios. `returnBounds` supplies the phase and lower bound
for each $b_P$, and bounds the squared norms of $J_P T$ and $T O_P$
by multiples of $|b_P|$. By `chamberFactors` there are coherent products
$q_P$ of phase polynomials, nonzero on $S$, for which $q_P^2 b_P$ is a
torus unit. Take
\[
 r_P=1/q_P,\qquad U_P=q_P J_P T,\qquad V_P=q_P T O_P,
 \qquad m_P=1/(q_P^2 b_P).
\]
The reciprocal product has the required shift law by `scale_shift`.
The torus unit gives a pole-free presentation for $m_P$ and a bound on
$|q_P^2 b_P|$. Hence both $U_P,V_P$ are bounded, and `scaled_arrow`
removes their poles.

Finally let $W=O_P(s)J_P(t)T$. Commutation and idempotence give $TW=W$.
Consequently $r_P(s)r_P(t)V_P(s)U_P(t)=W$ and $B_P(z)W=b_P(z)W$.
Multiplying the latter identity by $m_P(z)$ gives the desired factor
$r_P(z)^2$. The projections sum to the identity, which completes the
finite decomposition.
