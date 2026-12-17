# Differentiating invariant functions on dual number kernels

This module supplies an infinitesimal argument for the affine slice in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9. Its source is the first order description of the adjoint action and the symmetric algebra description of Lie algebra functions.

For a test algebra $A$, `dual a b` represents $a+\varepsilon b$ in $A[\varepsilon]/(\varepsilon^2)$. The vector `jet x y` is $x+\varepsilon y$ over this algebra, formed by first extending both vectors along the inclusion of constants. For a linear generator its evaluation is the dual number whose entries are the corresponding functionals applied to $x$ and $y$. Induction on the symmetric algebra using the sum and product rules gives `differential`. For every function $P$ and point $x$ it produces an $A$-linear functional $D$ satisfying
$$
P(x+\varepsilon y)=P(x)+\varepsilon D(y).
$$
In polynomial coordinates `vary_aeval` proves by induction that perturbing coordinate $j$ by $\varepsilon$ gives the value of the formal partial derivative in the second component.

For ground field Lie vectors $u,x$, `Lie.adjoint_constant_eq` computes the action of the infinitesimal group element for $u$ on the constant vector $x$. In finite coordinates `Lie.adjointDifferentialLieHom_apply_bracket` identifies its first variation with $[u,x]$. Naturality and linearity extend this calculation to $x=f+\sum b_i v_i$ with $b_i\in A$. Adjoint invariance makes the first variation of $P$ along this orbit zero. Thus `differential_orbit` gives
$$
D\left([u,f]+\sum_i b_i[u,v_i]\right)=0.
$$
All brackets displayed here are taken over the ground field and extended into the test algebra.
