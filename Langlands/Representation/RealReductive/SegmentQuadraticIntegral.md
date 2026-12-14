# Localized quadratic integrals on the full group

Let $V$ be the Lie algebra domain `segmentSource`. The bilinear form `groupPhase` is the negative of the trace form from the ambient left regular representation. It is symmetric, nondegenerate and invariant under the adjoint action. For a weight $W$ and real parameter $s$, `phaseFactor` multiplies $W(X)$ by $\exp(i B(X,X)/s^2)$, where $B$ denotes this form. In particular an invariant weight gives an invariant factor.

For a function $f$ on the full zero group, real density $j$ and real ambient cutoff $\chi$, define `segmentAmplitude` by
$$a(X)=j(X)\chi(\exp X)W(X)f(\exp X)$$
on $V$, extending by zero elsewhere. The argument of $\chi$ is the ambient representative. With $j(0)=W(0)=\chi(1)=1$ we get $a(0)=f(1)$.

Suppose the closed support of $\chi$ lies in the segment logarithm domain and $f$ has compact support. The closed support of the group multiplier for $W$ times $f$ is compact and contained in $\exp V$. Its continuous image under the inverse coordinates is a compact subset of $V$ containing the support of $a$. Thus the extension vanishes locally outside $V$. If $j$ is smooth on $V$, $\chi,W$ are smooth and $f$ is smooth in zero group coordinates, this gives global smoothness. The pullback of $f$ is smooth by identifying the full exponential with the intrinsic zero group exponential after the linear inclusion of Lie algebras available when the zero group is full.

Assuming openness of $\exp V$ and the integral change of variables with density $j$, the quadratic integral of $a$ equals the group integral of $f$ times the segment multiplier for `phaseFactor`. The identity uses only continuity of $f,\chi,W$ in addition to the support conditions. The multiplier supplies the support restriction needed for the change of variables, and the zero extension agrees with the resulting restricted integral.
