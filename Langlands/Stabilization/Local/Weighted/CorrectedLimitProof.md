# Proof of the comparison of corrected limits

The theorem `correctedLimitComparison` follows the finite-sum argument of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.9(4)–(6), pp. 210–211. It uses the product formula of (4) and the
ordinary bound II.1.7(12) in the explicit forms assumed in the statement.

First, the third part of `twistedCorrectionRegularity` (module
`TwistedCorrectionProof`), applied to the hypotheses on the rational
characters and the ray sums, gives a nontrivial general-position filter
and eventual equality of the comparison family with its value at one. On the
intersection of this event and the event where the product formula holds, put
$b_K=[c(1)]_K$. The lemma `exchange` rewrites the sum as

$$
\sum_L \left(\sum_{K\ge L} b_K w(t,K,L)\right) J(t,L)
= \sum_K b_K \left(\sum_{L\le K} w(t,K,L) J(t,L)\right).
$$

It replaces each filtered sum by a sum with a zero term outside the order
relation and interchanges the two sums. The inner sum on the right is
`inducedSum` at $K$.

The lemma `estimate` chooses the constants $C_K$ in the ordinary bounds and
intersects their finitely many events. Distributing subtraction over the sum
and taking norms bounds the error from $\sum_K b_K J_0(K)$ by
$\sum_K |b_K|C_K d(t)^s$. Since $d(t)$ is eventually nonnegative, increasing
the coefficient to $1+\sum_K |b_K| C_K$ gives a strictly positive constant
even if every $b_K$ vanishes.

Finally `convergence` uses continuity of the positive real power at zero.
The norm of the difference is squeezed between zero and a constant times
$d(t)^s$, giving convergence. Nontriviality of the filter then identifies
`limUnder` with the comparison sum.
