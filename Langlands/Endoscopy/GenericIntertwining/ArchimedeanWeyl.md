# Composition of Weyl integrals on smooth sections

AGIKMS v3 §1.7 (pp. 24–25) defines the unnormalized operator on a quotient of the target unipotent radical. The reduction in §2.3 (p. 41) needs multiplication of these operators. This module derives the integral calculation for the smooth induction model of `ArchimedeanModels` in an absolute convergence region.

Write $N_P$ for `radical P`. With $F(g)=f(g^{-1})$, the expression $f(w^{-1}ug^{-1})$ becomes $F(gu^{-1}w)$. Right $N_P$-invariance follows from the section law with identity Levi and zero split parameter. Thus for $u,v\in N_Q$ with $w^{-1}vu^{-1}w\in N_P$ the two values coincide. `WeylLift.kernel` descends this function to $(N_Q\cap wN_Pw^{-1})\backslash N_Q$. `WeylLift.Realizes` requires Bochner integrability and equality with the given smooth operator on every section at every point.

For successive lifts $a,b$ and a lift $w=baz$, `Product` records representatives $u(x),v(y)$ on the two quotients and a correction $z$ in the zero Levi subgroup of the source. It requires that $bu(x)b^{-1}v(y)$ belong to the final radical. Its class defines `Product.chart`. Substitution in the kernel gives

$$
 F(gv(y)^{-1}bu(x)^{-1}az)
 = \sigma(z^{-1}) F(gv(y)^{-1}bu(x)^{-1}a).
$$

`Product.eq_comp` assumes the chart carries the product of the two s-finite measures to the final measure and that all three operators realize the integrals. It pulls back the last integral, integrates first in $x$ by Fubini, and moves the continuous linear action through both integrals. The result is the value of the composite followed by $\sigma(z^{-1})$. Existence of appropriate charts, measure normalization, convergence, and continuation outside that region are separate questions.
