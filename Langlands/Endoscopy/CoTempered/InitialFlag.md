# Passing through a flag of Jacquet functors

`InitialFlagStatement` derives the projection data for an ordered induction from calculations on individual simple models. It is an intermediate result for the reconstruction in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124. The flag argument is a derived method of handling repeated factors.

Take a table with Jacquet data $D$ over a topological field and operators $N$ satisfying `D.Tower` and `D.Actual N`. Fix an initial label $q$, line $b$, and natural numbers $m,y$. `InitialFlag.Chain` uses $m+y$ successive cuts of rank $D.\mathrm{rank}(b)$. At cut number $j$ starting with $1$, the index is $2\max(j-m,0)+1$. This gives $m$ indices equal to $1$, followed by $3,5,\ldots,2y+1$.

Each `Stage` specifies a residual group index $H$, a group $M$ with topology, a full finite-length smooth complex module $X$ of $M$, and simple models $Y_\tau$ of $M$ indexed by residual labels $\tau$ of $H$. Write $t(\tau)$ for the class of $Y_\tau$. The initial stage is the group at $q$, with its table models and $X$ the model of $q$.

For a `Step` to a stage denoted by primes, require an available table Levi from $H$ to $H'$ of the indicated rank. An actual functor $F$ on the smooth representations preserves finite length and short exact sequences of finite-length objects, with $X'\simeq F(X)$. A test $P$ of simple classes on $M'$ satisfies `InitialProjection.Detects` on each finite-length quotient of $X'$. The single-model hypothesis for index $d$ is
$$
\operatorname{factors}(F(Y_\pi))\big|_P = \mathrm{read}_{t'}\bigl(N(b,d)[H,\pi]\bigr)
$$
for every label $\pi$ of $H$. Here `InitialFiber.read` restricts to $H'$ and restores the factors in the prescribed models. The formal step allows any functor with these properties. The intended functor is the next normalized Jacquet functor.

For the last stage take the normalized Jacquet module of $q$ along a semidirect decomposition with closed unimodular radical, assumed of finite length. Let $a$ be any label at its residual group $H$ and $Y$ any smooth module equivariantly equivalent to normalized induction of the last $Y_a$ to the original group. Then `JacquetProjection.Data` exists for $q$, the vector `ascentJacquet N b m y` applied to $[q]$, the label $(H,a)$ and $Y$. In particular, one quotient of the full Jacquet module realizes all selected multiplicities. No singleton support condition is needed for this step. Applying this result requires the indicated flag, comparisons and individual column identities.
