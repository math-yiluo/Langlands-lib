# Inversion on positive multiples

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.4, printed pp. 191–193, defines the split coefficients
by subtraction and uses their sums over positive multiples in the
proof of (2). `SplitRhoLaws` states the finite calculation with the
leading vector $c(\beta)$ as input. In `modifiedRhoSplit` this input
is Arthur’s scalar in $G_\beta$ times the coroot.

For a finite set $R$ of nonzero roots, `positiveMultiples R β` is
$R\cap\mathbb Z_{>0}\beta$. The iteration starting from zero stabilizes
after at most $|R|$ steps. Its value $\rho$ vanishes off $R$ and satisfies

$$
\rho(\beta)=c(\beta)-\sum_{n>1,\ n\beta\in R}\rho(n\beta),
\qquad
\sum_{n\geq 1,\ n\beta\in R}\rho(n\beta)=c(\beta)
\quad (\beta\in R).
$$

The second formula determines $\rho$ on $R$. If every $c(\beta)$ lies
on the real line through $\beta$, then so does every $\rho(\beta)$.
Moreover $\rho(\beta)$ is unchanged on replacing $R,c$ by another pair
with the same roots and leading vectors on $\mathbb Z_{>0}\beta$.
These claims come from strict norm increase along every chain of higher
multiples and closure of the positive multiples under further multiplication.
In particular the locality assertion isolates the finite part of (3).
The comparison of Arthur’s coefficients in different groups and the descent
to the ground field are separate from this calculation.
