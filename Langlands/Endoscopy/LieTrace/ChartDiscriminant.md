# Adjoint discriminants in exponential coordinates

Let $G$ be an affine group scheme locally of finite type over a nonarchimedean local field $F$ of characteristic zero. For $g\in G(F)$ set $B_g=1-\operatorname{Ad}(g)$ on $\mathfrak g$. `groupDiscriminant` is the determinant of $B_g$ acting on $\mathfrak g/\ker B_g$.

`ChartDiscriminantStatement` asserts that on a neighborhood of zero in $\mathfrak g$, every pair $(X,g)$ satisfying the Lie exponential relation has

$$
 \ker B_g=\ker\operatorname{ad}X,\qquad
 |\det(B_g\mid\mathfrak g/\ker B_g)|_F
   = |D^G(X)|_F .
$$

The Lie discriminant on the right is also a determinant on the quotient by the kernel. The absolute value is residue-normalized. The statement covers singular points and makes no assertion of nonvanishing there.

This local identity supplies the discriminant comparison for the exponential reduction in Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.3, p. 63. It is the fixed-space part of the exponential determinant calculation applied to the adjoint representation.
