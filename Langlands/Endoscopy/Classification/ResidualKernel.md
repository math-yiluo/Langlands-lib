# The ordered character on the image of the regular rows

Fix ordered cuts $Y$ for the transfers $D$ at $x,s$. Write $a,b$ for the two factor keys. For each simultaneous regular index $\delta$ let $U_\delta,V_\delta$ be the positive and negative orbital distributions at these keys (`posRow` and `negRow`).

`KernelRows` is a sufficient geometric condition for evaluating a sum of pairs independently of the choice of summands. It requires two kinds of principal matches with the zero twisted GL test.

* At $a$, every connected test killed by all $U_\delta$ must match zero.
* At $b$, for each $\delta$, every connected test killed by the $V_\epsilon$ with $U_\epsilon=c U_\delta$ for some $c\in\mathbb C^\times$ must match zero.

The second condition accounts for the restriction to simultaneous rows. It must hold separately over each positive distribution up to scaling. Both conditions are assumptions about the chosen orbital and matching data.

`KernelRows.sum_eq` assumes ECR1 at $a$ and $b$. For any two finite families of ordered pairs of connected tests with equal sums of `targetVector`, it proves equality of the sums of `Endoscopic.value`. The lengths can differ and may be zero. The theorem needs no ambient ECR2. Under `Geometry` and the support condition, `matchesSum_iff` in `ResidualOrbits` supplies the vector equality for two sums matching the same test.

For the proof use `Generic.tableStable` at the two keys, denoted by $T,S$. On connected tests these give the corresponding `connectedValue`, so ECR1 implies vanishing on any principal match with zero. Transport along the equalities in the two `Side` records identifies each ordered value with $T\otimes S$ on the corresponding `pair`. The span `connectedProducts` is preserved in the following sense. Partial evaluation in either variable by any distribution gives a test supported on the identity component of the other factor. This follows on generators by the pure tensor formulas, then by linearity.

Let $k$ be the difference of the two sums of transported pairs. By `targetVector_eq` from `ResidualLeviOrbits`, $(U_\epsilon\otimes V_\epsilon)(k)=0$ for all $\epsilon$. Fix $\delta$ and evaluate $k$ first by $U_\delta$. Every $V_\epsilon$ in the indicated fibre kills this partial evaluation by tensor Fubini and cancellation of the nonzero scalar. The negative condition and ECR1 imply $(U_\delta\otimes S)(k)=0$. Thus every $U_\delta$ kills the partial evaluation by $S$. The positive condition and ECR1 now imply $(T\otimes S)(k)=0$, giving the desired equality.
