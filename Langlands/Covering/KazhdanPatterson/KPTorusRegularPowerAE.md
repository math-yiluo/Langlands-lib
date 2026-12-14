# Almost everywhere regular powers on a rational torus modulo scalars

`kpTorusRegularPowerAE` proves `KPTorusRegularPowerAEStatement`. Let $F$ be a nonarchimedean local field of characteristic zero and $n>0$. For any rational Weyl torus $T$ of $\mathrm{GL}_r(F)$, put $W=T\cap Z(\mathrm{GL}_r(F))$. With respect to any Borel Haar measure on $T/W$, almost every class has a representative $t\in T$ such that $t^n$ is regular semisimple.

## Derivation

First consider Haar measure on $T$. The set of elements whose powers are regular is open by continuity of the power map and openness of the regular locus. If its complement had positive measure, it would contain a measurable subset $S$ of finite positive measure by sigma-finiteness. Use `kpWeylTorusPowerIntegral` with the indicator of $S$ and the zero function. Indeed, the indicator vanishes on each fibre over a regular element. This gives $0=|n|_F^r\mu(S)$, impossible in characteristic zero.

For the passage to the quotient, the proof shows that a continuous open surjective homomorphism $f:X\to Y$ of second countable topological groups with sigma-finite Borel Haar measures sends every open conull set $A$ to a conull set. For fixed $y=f(t)$ we have $f(x)y\in f(A)$ for almost every $x$ by quasi-invariance under right multiplication by $t$. The event is measurable in the pair since $f(A)$ is open. Fubini gives an $x$ for which the property holds for almost every $y$, and left invariance removes the factor $f(x)$. Apply this to the projection $T\to T/W$.
