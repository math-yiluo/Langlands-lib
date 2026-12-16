# Dividing a morphism of p-divisible groups

`Langlands.PDivisibleGroup.levelDivision` proves `LevelDivisionStatement`.
Fix a prime $p$, a perfect field $k$ of characteristic $p$ and a morphism
$f:G\to H$ with $f_n=0$. Take the realization over $k$ from
`Langlands.finiteDieudonne` and pass to the inverse limits of the finite
Dieudonné modules. The pullback $t=M(f)$ goes from $M(H)$ to $M(G)$.
For $x\in M(H)$, `ev_pull` evaluates $t(x)$ at level $n$ by applying
$M(f_n)$ to the level $n$ coordinate of $x$. This vanishes by additivity.
By `DieudonneSystem.ev_eq_zero_iff` there is thus a $y\in M(G)$ with
$p^n y=t(x)$.

`divideIntertwiner` chooses such a $y$ for each $x$. The target is free
over the Witt ring, in which $p^n$ is nonzero. Hence multiplication by
$p^n$ is injective. Multiplying by $p^n$ and cancelling verifies that
the chosen function $s$ is additive and Witt-linear. The proof writes
multiplication by $p^n$ as repeated addition, so both semilinear operators
$F$ and $V$ preserve these multiples. The same cancellation then shows
that $s$ commutes with each operator.

Finally `FiniteDieudonneRealization.homEquiv` carries the integral Hom group
from $G$ to $H$ bijectively and additively to the intertwiners from $M(H)$
to $M(G)$. Its inverse sends $s$ to a tower map $g:G\to H$. Under the
correspondence $p^n g$ maps to $p^n s=t$, proving $p^n g=f$. The argument
also works at $n=0$, when the multiple is by one.
