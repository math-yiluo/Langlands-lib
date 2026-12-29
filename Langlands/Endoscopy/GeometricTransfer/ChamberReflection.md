# Differentiating reflected values

This is an auxiliary step toward extending functions from individual
chambers as in Mœglin–Waldspurger, vol. 1, I.5.2, proof of (3),
pp. 122–123. The construction follows from the chain rule and the
moment identities of `ChamberExtrapolation`.

Fix extrapolation nodes $b_i$. For a real normed space $F$, `Operators`
consists of endomorphisms $A_i$ of $F$ such that

$$
\sum_i \|A_i\| b_i^k <\infty, \qquad
\sum_i b_i^k A_i = \delta_{k,0}\operatorname{id}_F \quad(k\geq 0).
$$

`Extrapolation.operators` takes the scalar weights times the identity.
For a continuous linear endomorphism $P$ of a real normed space $V$,
put $R_i=\operatorname{id}_V-b_i P$. The intended application takes
$P(x)=\ell(x)v$ with $\ell(v)=1$, so the maps $R_i$ reflect the negative
half-space into the positive one.

`Operators.derivative` gives weights on $\mathcal L(V,F)$ by
$L\mapsto A_i\circ L\circ R_i$. This is the operation on the derivative
at $R_i x$ that occurs when differentiating $A_i(f(R_i x))$.
For fixed $L$ the formula splits into $A_i\circ L$ and the subtracted
term $b_i A_i\circ L\circ P$. The proof of `chain_moment` applies
continuous linear maps to the operator sums of orders $k$ and $k+1$.
The second sum vanishes even for $k=0$. Absolute convergence follows
from the bound $\|R_i\|\le b_i(1+\|P\|)$, so passing to derivative
weights costs at most one additional moment.
