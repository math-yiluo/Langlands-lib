# Determinants on the moving part and the index of the fixed image

`Langlands.Stabilization.Descent.tamagawaTwist` proves
`TamagawaTwistStatement`. The argument implements the lattice computation of
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, pp. 100–101, used in
Mœglin–Waldspurger, vol. 2, VII.7.14, p. 914.

Write $D=1-\theta^{-1}$, $B=D(A)$, $F=A^\theta$ (`thetaFixed θ`) and
$K=\ker f$. Since $a-\theta^{-1}a=0$ exactly when $\theta a=a$, the kernel
of $D$ is $F$. Invariance of $f$ gives $B\le K$, the first assertion of the
statement. Injectivity on $F$ gives $F\cap K=0$, hence $F\cap B=0$, so the
endomorphism $g=D|_B$ of $B$ is injective.

Restriction from $\operatorname{Hom}(A,\mathbb R)$ to
$\operatorname{Hom}(B,\mathbb R)$ is surjective by divisibility of
$\mathbb R$. Its kernel equals the kernel of precomposition by $D$.
`det_restrictRange` uses the induced isomorphism to conjugate the operator
on the quotient in `splitDet` to precomposition by $g$.

The group $B$ is finite free. In real coordinates obtained by evaluation
on an integral basis of $B$, precomposition by $g$ has matrix the transpose
of the integral matrix of $g$ cast to the reals. Thus its absolute determinant
is the absolute value of the integral determinant. This is positive by
injectivity, and `Submodule.natAbs_det_equiv` identifies it with
$[B:g(B)]$. Since $D:A\to B$ is onto with kernel $F$, this is $[A:F+B]$.

Finally `fixed_image_index` factors this index through $F+K$. Mapping by
$f$ gives $[A:F+K]=[f(A):f(F)]=j$. As $(F+B)\cap K=B$, the other factor
is $[F+K:F+B]=[K:B]=k$. Thus `splitDet θ` equals $[A:F+B]=jk$ and is
positive; in particular $k\neq 0$, which permits division by $k$ in the
reals and gives the quotient formula for $j$.
