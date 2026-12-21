# Separation by compression and invariant test symmetrization

`Langlands.Endoscopy.Tempered.WeakGlobalization.realLeviSeparation` proves `RealLeviSeparationStatement`. This is the analytic and orbit calculation for the local criterion described there.

## Passing a relation to all smooth compactly supported tests

Fix $f$ and direct the tuples of finite subsets of the Harish-Chandra spaces by inclusion. Choose the simultaneous raw tests and idempotents given by `Compresses`. For a fixed representation and a vector $x$, choose a Harish-Chandra vector $y$ within $\varepsilon/2$ of $x$ by `dense_harishChandraSpace`. Eventually $P$ fixes $y$ because the tuple includes $y$ in this coordinate. Then

$$
 \|Px-x\| \leq \|P(x-y)\|+\|y-x\|\leq 2\|x-y\|<\varepsilon.
$$

This proves strong convergence to the identity. The proof uses contractivity and the fixing property here. Admissibility and finite rank describe the intended source of the data and are not needed again given the character and compression hypotheses.

For $T=\pi_i(f)$ the character hypothesis gives trace class and identifies the trace. Cyclicity and idempotence give $\operatorname{tr}(PTP)=\operatorname{tr}(TP)=\operatorname{tr}(PT)$. By `operatorTrace_comp_tendsto_of_strong` these numbers converge to $\operatorname{tr}(T)$. Because the raw test is common to all the representations at each index, the finite sum in a relation vanishes along this net. Its limit vanishes for every $f$. The theorem `globalCharacter_linearIndependent_of_pairwise_inequivalent` now gives zero for each coefficient.

## Restricting tests

The transport equivalence, change of variables by the measure-preserving involution and cyclicity give $\Theta_i(f\circ\theta)=\Theta_{\bar i}(f)$. Evaluate a relation on $f+f\circ\theta$ for arbitrary raw $f$. Each occurrence of $i$ now contributes $w_i(\Theta_i+\Theta_{\bar i})$.

For a fixed inducing member $m$, linear independence on raw tests gives a linear functional on functions on raw tests taking $\Theta_i$ to $w_i^{-1}$ for classes assigned to $m$ and to zero otherwise. The proof takes a left inverse of the map forming finite linear combinations and composes it with these prescribed values. Invariance of the assignment and weights makes the result on each symmetrized occurrence equal to $2$ for $m$ and zero for every other member. This includes fixed classes, where the two contributions are the same term. Thus the coefficient at $m$ times $2|J_m|$ vanishes. Nonemptiness of $J_m$ gives the result.
