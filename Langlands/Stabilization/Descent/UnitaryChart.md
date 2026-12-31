# The rational unitary identity in the pinned chart

`UnitaryChartStatement` asks for a witness to the geometric example with
specified choices retained. `UnitaryTransportStatement` gives the change of
basis and the resulting central correction. Both are statements here.

The group, twist, quasi-split chart, twisted inner form, splitting and
matrix map of `UnitaryOrbit.Chart` are the witnesses `G,hG,θ,L,D,e,ρ` of
`TwistedElliptic.PairExpansionUnitaryGeometricStatement`. In particular
`ss` through `full` give its entire conjunction, in order. The point in
question is the rational identity in the twisted chart. `regular` concerns
the split centre. It asserts no regularity of the semisimple element.
`missed` excludes every special endpoint even after geometric translation.
The same `D` occurs throughout.

The additional conditions specify the choices in the construction of
`PairExpansionUnitaryGeometricProof`. The companion modules
`PairExpansionUnitaryArithmetic` and `PairExpansionUnitarySplitting` give
the quadratic and matrix conventions. Write $K=\overline{\mathbb Q}$,
$\lambda=$ `C.a`, $i=\lambda^2$ and $E=\mathbb Q(i)\subset K$. Since
$\lambda^4=-1$, this is a primitive eighth root and `outer` detects the
nonidentity restriction to $E$. The `action` on the split $SL_4(K)$ is
entrywise on $\Gamma_E$ and otherwise entrywise followed by
$X\mapsto P X^{-t}P^{-1}$, for $P=\operatorname{diag}(1,1,1,-1)$.
These are the descent equations of the special unitary group of $P$.
The field is specified inside $K$ by its generator, so the choice of sign
for the fourth root in the arithmetic construction has no effect on the
subgroup $\Gamma_E$.

Use $d=\operatorname{diag}(1,-1,1,-1)$, $S$ the antidiagonal of ones,
$J=dS$ and $R=\lambda P J^{-1}$. The coordinates `C.m` on the quasi-split
group are obtained by pulling back through `D.groupIso`. The specified
pinned automorphism is $\theta_J(X)=JX^{-t}J^{-1}$. The origin has matrix
$R$, and the group cochain is $1$ on $\Gamma_E$ and $R$ on its complement.
The distinction matters because the cochain alone in the construction of
`PairExpansionUnitaryExampleProof` does not specify the origin. Existence
with all these choices, including preservation of a Galois-compatible
pinning, is part of `UnitaryChartStatement`.

The rows of `g` are
\[
(1,i,0,0),\quad (0,0,1,1),\quad (0,0,1,-1)/(2\lambda),\quad
(1,-i,0,0)/(2\lambda).
\]
Their determinant is $i/\lambda^2$ and their Gram matrix for $\lambda P$
is $S$. Thus $gR\theta_J(g)^{-1}J=g(\lambda P)g^t=S=dJ$.
The transport statement requires an actual lift $x$ of $g$ with this
value of `C.q x`, the translate of the rational identity.

For $\epsilon=0,1$ according to `outer` being false or true, the pinned
Galois action on group matrices is $\theta_J^\epsilon\sigma$. This follows
by removing conjugation by the group cochain from `action`. In the chart
convention the central factor `D.z` equals
$u_\sigma\,{}^\sigma R\,\theta_J(u_\sigma)^{-1}R^{-1}$, where
${}^\sigma R$ uses that pinned action. Thus its scalar is $\sigma\lambda/\lambda$
for $\epsilon=0$ and the inverse for $\epsilon=1$. Its square is
$(-1)^\epsilon$. The inverse central factor acts on the twisted origin.

This calculation specializes the contracted product and the central
translation in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.1.1–2, printed pp. 749–752, especially (2) on p. 752
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The particular matrices come from the unitary example in the Library.
No assertion about transfer or nonvanishing enters either statement.
