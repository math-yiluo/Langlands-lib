# A line transverse to the Pfaffian fiber

`Langlands.Endoscopy.Tempered.PfaffianLineStatement` is the algebraic
nonvanishing calculation for the extra even orthogonal invariant in the
regular orbital comparison motivated by [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It comes from varying the last alternating
plane in the paired normal form.

Let $A$ be a skew-symmetric matrix of size $2m+2$ and rank at least $2m$
over a field $F$ of characteristic zero. Fix a bijection $e$ from
$\mathrm{Option}(\mathrm{Fin}(m))\times\{0,1\}$ to the matrix index set.
For $P=\operatorname{pfaffianSum}(e,-)$, there exists a skew-symmetric
matrix $Y$ satisfying
$$
P(A+tY)=P(A)+t\qquad(t\in F).
$$
