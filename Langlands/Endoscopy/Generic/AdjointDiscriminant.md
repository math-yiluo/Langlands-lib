# Twisted adjoint determinant at a square dilation

`AdjointDiscriminantStatement` works over a characteristic-zero local
field $F$ with complete nontrivial ultrametric norm. Write $|\cdot|_F$
for its residue normalized absolute value. Let $L$ be a complete
finite-dimensional normed $F$-algebra with a linear map $S$ reversing
multiplication. Take a group automorphism $\theta$ of $L^\times$ with
$S(g)=\theta(g)^{-1}$. Suppose $e:W\times V\to L$ is a linear
isomorphism of finite-dimensional normed spaces satisfying
$S(e(w,v))=-e(-w,v)$. Write $i(v)=e(0,v)$, so $i(V)$ is the fixed
space for $-S$. Let $d_x$ be endomorphisms of $V$ with
$i(d_x z)=[i(x),i(z)]$.

There is a neighborhood $U$ of zero in $V$ with the following property.
For $t\in F^\times$ and $x\in V$ with $t^2x\in U$, let $y,p\in L^\times$
satisfy
$$
g=p^{-1}y\theta(p)=\exp(i(t^2x)),\qquad \theta(g)=g.
$$
Set $D_y(z)=z+yS(z)y^{-1}$. Then
$$
\ker D_y=p\,i(\ker d_x)\,p^{-1}.
$$
Writing $\det'$ for the determinant modulo the kernel and
$m=\dim_F(V/\ker d_x)$, one has
$$
|\det' D_y|_F=|2|_F^{\dim_F W}(|t|_F^2)^m |\det' d_x|_F.
$$

This is the local adjoint calculation for the moving and fixed spaces
in `SignedSplittingStatement`. Conjugation by a small exponential is
governed by the commutator, so the fixed and moving determinants can be
compared by `ExponentialDiscriminantStatement`. The hypotheses allow the
representative $y$ itself to lie outside the chart. The formula computes
the absolute discriminant and leaves the remaining terms of a transfer
factor separate.
