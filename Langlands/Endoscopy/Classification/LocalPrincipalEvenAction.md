# Geometric image and coefficient action for the even special orthogonal group

`PrincipalCuts.EvenActionStatement` describes the ordinary representation
used in `PairedAction` for `EvenOrthogonal.MatrixModel.scheme m d`. This
is a matrix calculation for the principal cuts motivated by Xu, *On
Mœglin's parametrization of Arthur packets for p-adic quasisplit Sp(N)
and SO(N)*, Appendix A, equations (A.2) and (A.3) and the discussion
of relevance after Proposition A.4. It derives its coordinates from
`LocalPrincipalNonsplitWing` and uses the matrix group specified by
`LocalPrincipalOrdinaryLifts`.

Let $F$ be a complete nontrivially normed ultrametric field of characteristic
zero. Fix an $F$-algebra isomorphism $e$ from `AlgebraicClosure F` to a
normed algebraic closure $K$ of $F$. Take $m\geq 0$, $d\in F^\times$ and
$r\in K^\times$ with $r^2=d$. In dimension $2(m+1)$ let $B$ be the
identity off the middle plane and send $(u,v)$ there to
$((u+v)/2,(u-v)/(2r))$. Write $a$ for `evenGeometricMatrix` with
coefficients transported by $e$.

The assertion gives a representation $\rho(x)=B^{-1}a(x)B$ of the
geometric points. Its image consists of all determinant-one matrices
preserving the antidiagonal form with coefficients one. For each
$F$-automorphism $\sigma$ of the geometric point field, the induced
automorphism $f_\sigma=e\sigma e^{-1}$ preserves the norm on $K$. We have

$$
\rho(\sigma x)=c_\sigma^{-1} f_\sigma(\rho(x)) c_\sigma ,
$$

where $f_\sigma$ acts entrywise and $c_\sigma$ is the identity if
$f_\sigma(r)=r$ and the middle transposition matrix otherwise. An
automorphism moving $r$ exists exactly when $d$ is nonsquare in $F$.
This describes the ordinary image and descent. The norm chart, the
twisted general linear action and the Levi images require separate data.
