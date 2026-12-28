# Twisted discriminant in the signed exponential chart

Work over a characteristic-zero nonarchimedean local field $F$ with a
complete nontrivial ultrametric norm. Let $E/F$ be finite with $E$ a
complete nontrivially normed ultrametric field and normed $F$-algebra.
An $F$-automorphism $\sigma$ of $E$ with $\sigma^2=1$ gives the signed
adjoint $S$ on $(n+1)$-square matrices and the twist $\theta$ on their
general linear group. The linear equivalence `signedTangentAction` at
$y$ is $A_y(z)=-yS(z)y^{-1}$. This is the action obtained by composing
the linear term of signed inverse transpose with conjugation by $y$.

In `SignedAdjointDiscriminantStatement`, identify a finite-dimensional
normed $F$-space $T$ with the $-1$ eigenspace of $S$ via a linear
injection $i$. Suppose the endomorphisms $d_x$ satisfy
$i(d_x z)=[i(x),i(z)]$. Write $X,Y$ for `signedMovingUpper` and
`signedMovingLower`, $|\cdot|_F$ for the residue normalized absolute
value, $r$ for the Haar modulus of scalar multiplication on $F$, and
$\delta=r(2)^{\dim_F(X\times Y)}$.

There is an open neighborhood $U$ of zero in $T$ such that whenever
$t\in F^\times$, $t^2x\in U$, and $g=p^{-1}y\theta(p)$ satisfies
$\theta(g)=g$ and $g=\exp(i(t^2x))$, the following hold.

* The fixed space of $A_y$ is $p\,i(\ker d_x)\,p^{-1}$.
* With $m=\dim_F(T/\ker d_x)$, the positive square root convention for
  the absolute determinant on the quotient by the kernel gives
  $$
  \sqrt{|\det'(1-A_y)|_F}
     =\sqrt{\delta}\,r(t)^m\sqrt{|\det' d_x|_F}.
  $$
  The equality in Lean uses the complex coercions of these real factors.

This specializes the two-block determinant calculation in
`AdjointDiscriminantStatement` using the triangular splitting of the
signed adjoint. Taking square roots converts the dilation on the
commutator to the power appearing in `Tempered.dilationRadius`.
