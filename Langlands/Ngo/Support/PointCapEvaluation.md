# Evaluating the cap operator on a proper fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, constructs a cap by pushing forward the action trace. The degree minus one operation in §7.4.6 has a shift of $[-1]$ on the target. `PointCapEvaluationStatement` gives a formal test for the value of such an operation on ordinary cohomology over a point.

Let $X$ be proper over a field $K$ of positive characteristic different from the prime $\ell$. Write $f:X\to\operatorname{Spec} K$ and $A=f_!\mathbf1_X$ for the compact image with $\overline{\mathbf Q}_\ell$ coefficients. For a class $x:\mathbf1_X\to\mathbf1_X[m]$, `properCupClass` is the adjoint $b_m(x):\mathbf1[-m]\to A$ of the composite
$$
f^*(\mathbf1[-m])\simeq\mathbf1_X[-m]\xrightarrow{x[-m]}\mathbf1_X[m][-m]\simeq\mathbf1_X.
$$
Properness gives the required adjunction. The comparison `properCupEquiv` expresses $b_m(x)$ in the graded unit morphism space of the ambient derived category.

Fix $u:A[1]\to A$ and let $v:A\to A[-1]$ be its shift adjoint. For a class $y$ in degree $m-1$, the operator `pointCapMap` of $v$ takes the comparison image of $x$ to that of $y$ if and only if
$$
b_{m-1}(y)=u\circ b_m(x)[1]\circ \big(\mathbf1[-(m-1)]\simeq\mathbf1[-m][1]\big).
$$
This uses compatibility of the inclusion of bounded constructible complexes with shifts and the counit of the shift adjunction. It applies to any $u$, independently of how the cap morphism is constructed. No perverse truncation enters this test.
