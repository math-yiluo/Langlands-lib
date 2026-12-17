# Trace obstruction for the full Levi

`glTwoObstruction` proves [GLTwoObstructionStatement](GLTwoObstruction.md).
Let $v$ be the multiplicative valuation on $F$ and assume $v(2)=1$ and
$0<v(\pi)<1$. Since $2\ne 0$, the two diagonal entries of
$D=\operatorname{diag}(1,-1)$ are distinct. Adding $\pi^{-1}I$ preserves
their difference, so $Y=\pi^{-1}I+D$ is also split regular semisimple.

Summing the diagonal entries gives $\operatorname{tr}(D)=0$ and
$\operatorname{tr}(Y)=2\pi^{-1}$. Thus
$$
Y-\frac{\operatorname{tr}(Y)}2 I=D,\qquad
v(\operatorname{tr}(Y))=v(\pi)^{-1}>1.
$$
For every $g\in\mathrm{GL}_2(F)$, `Matrix.trace_units_conj'` identifies
the trace of $g^{-1}Yg$ with that of $Y$. If the conjugate were integral,
`IsIntegralMatrix.trace` would bound the valuation of its trace by one,
contradicting the strict inequality.

Each of the four entries of $D$ has valuation at most one. If $g$ and
$g^{-1}$ are both integral, two applications of `IsIntegralMatrix.mul`
give integrality first of $g^{-1}D$ and then of $g^{-1}Dg$. Over a local
field this applies throughout the standard hyperspecial subgroup
$\mathrm{GL}_2(\mathcal O_F)$. The proof establishes the matrix obstruction
in the comparison with Waldspurger §5.7. The orbital integral interpretation
is discussed separately in the [statement](GLTwoObstruction.md).
