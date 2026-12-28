# Compact truncation of the adjoint kernel

Let $F$ be a characteristic-zero nonarchimedean local field and $G$ an affine group scheme locally of finite type over $F$. Fix kernel data $P$ for an additive character, in particular a symmetric nondegenerate invariant form and its self-dual measure $dX$ on the Lie algebra. For locally constant compactly supported complex tests define

$$
k(x,f,f')=\int_{\mathfrak g(F)} f(X)f'(\operatorname{Ad}(x^{-1})X)\,dX.
$$

This is `adjointKernel`. For any closed subgroup $A$ of $G(F)$ acting trivially on the Lie algebra, `quotientKernel` descends it to $A\backslash G(F)$. Given a measure $\nu$ finite on compact sets and a compact set $U$ in this quotient, `truncatedKernel` is

$$
K_U(f,f')=\int_U k(x,f,f')\,d\nu(x).
$$

`TruncatedKernelStatement` asserts absolute convergence of the inner integral, local constancy in the group variable and on the quotient, integrability over $U$, and the two equalities

$$
k(\cdot,f,\widehat{f'})=k(\cdot,\widehat f,f'),\qquad
K_U(f,\widehat{f'})=K_U(\widehat f,f').
$$

Both transforms use the positive sign. There is no complex conjugation on either test.

The definitions specialize to Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, p. 63, for the split central subgroup $A_G(F)$ and the compact truncation region with characteristic function $u(\cdot,T)$. The two equalities are the integral step of the proof of V.4, p. 64. This formulation isolates that step for arbitrary compact regions and makes the convergence and local constancy assertions explicit. Identifying the constant coefficient in a polynomial expansion requires a separate argument.
