# Trace polarizations on Hermitian triples

For an algebra with involution $\sigma$, `framePair` is the pairing underlying the diagonal line and hyperbolic plane of `HermitianHyperbolicChart`,
$$h(x,y)=\sigma(x_1)a y_1+\sigma(x_2)y_3+\sigma(x_3)y_2.$$
It is additive in each variable and Hermitian for symmetric $a$. Right multiplication $T_t$ on the three coordinates acts in the first variable by left multiplication by $\sigma(t)$ and in the second variable by right multiplication by $t$. It is an additive equivalence for a unit $t$.

Write $\operatorname{Tr}$ for the regular trace. Define `frameTracePolar` by $P(x,y)=\operatorname{Tr}(h(x,y)+h(y,x))$ and `frameTraceValue` by $Q_t(x)=\operatorname{Tr}(t h(x,x))$. For symmetric $t$ cyclicity of the trace gives
$$Q_t(x+y)=Q_t(x)+Q_t(y)+P(x,T_t y).$$
For a symmetric unit, cancelling $t^{-1}t$ inside the trace and using cyclicity gives $Q_{-t^{-1}}(T_t x)=-Q_t(x)$. The map $t\mapsto -t^{-1}$ preserves symmetric units by the involution law on units and is its own inverse. These are the algebraic identities for the change of frequency in `QuadraticPhaseSeries`.

In a finite-dimensional simple algebra over a characteristic-zero field, invariance of the regular trace under involution gives $P(x,y)=2\operatorname{Tr}(h(x,y))$ for symmetric $a$. If $P(x,\cdot)=0$, varying the three coordinates of $y$ separately and applying `regularTraceForm_nondegenerate` shows that $\sigma(x_1)a$, $\sigma(x_2)$ and $\sigma(x_3)$ vanish. Thus $x=0$ when $a$ is a unit.
