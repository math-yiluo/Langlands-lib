# Finite paired Gram matrices for the full signed fixed group

The theorem `signedFinite` proves `SignedFiniteStatement` at every universe level
of the acting group $H$. The data are a nonarchimedean local field $E$ of
characteristic zero, finite over $F$, with an $F$-involution $\sigma$; an
injective map $i$ from an $H$-set $T$ to the signed skew matrices,
$S(i(v)) = -i(v)$ for the signed adjoint $S$ = `signedAdjoint σ n`; and a
homomorphism $\iota : H \to \mathrm{GL}_n(E)$ whose image contains every element
fixed by the twist `glTwist σ n hσ`, with $i$ equivariant for conjugation
through $\iota$. The theorem says that the nilpotent elements of $T$ meet only
finitely many $H$-orbits.

## A finite set of entries

Give $E$ the star operation $\sigma$, so that $X^*$ denotes the conjugate
transpose $\sigma(X)^t$. The private lemma `SignedFinite.entries` starts from
the finite set $A$ of `Tempered.NilFrame.entries`, which contains $0$ and $1$,
is stable under negation, and contains a multiple $t^2c$ with $t \ne 0$ of
every $c \ne 0$. It takes all roots of $x^2 = \sigma(a)a$ and of
$x^2 = -\sigma(a)a$ for $a \in A$. This finite set contains $0$ and $1$ and is
stable under negation. If $\sigma(c) = \pm c$ and $c \ne 0$, choose $t \ne 0$
with $a = t^2c \in A$; then $x = \sigma(t)tc$ satisfies $x^2 = \pm\sigma(a)a$
with the same sign. This is the rescaling property required by
`UnitaryRegular.NilFrame.frameOfTriple` for either sign.

## The form and the triple

Write $J$ for the signed antidiagonal and $Q = J^t$. The matrix $Q$ is
invertible with $Q^* = \pm Q$, the sign being that of $(-1)^{n-1}$, and the
signed adjoint satisfies $Q\,S(u) = u^*Q$. Hence the skew matrices for $S$ are
the matrices $u$ with $u^*Q + Qu = 0$.

For a nilpotent $x = i(v)$, the theorem `skewTriple` applies to $S$ and to the
linear form $u \mapsto \operatorname{tr}_{E/F}(\operatorname{tr} u)$:
`signedTrace` supplies the anti-involution identities and the nondegeneracy of
the trace form, the matrix trace is cyclic, and nilpotent matrices have trace
zero. It gives skew matrices $h$, $f$ with $f$ nilpotent, $[x,f] = h$,
$[h,x] = 2x$ and $[h,f] = -2f$. Their skewness gives the three infinitesimal
isometry identities for $Q$.

## Comparing two nilpotents

`UnitaryRegular.NilFrame.frameOfTriple` now gives an invertible $P_x$ such that
all entries of $P_x^*QP_x$ and of $P_x^*(Qx)P_x$ lie in the finite set above.
The pair of these two matrices is a code with finitely many values. If the
codes of $x$ and $y$ agree, `UnitaryRegular.NilFrame.remove` shows that
$g = P_xP_y^{-1}$ satisfies $g^*Qg = Q$ and $g^*Qxg = Qy$. Cancelling $g^*Q$
gives $xg = gy$. The first equality also gives $S(g)g = 1$, so the twist fixes
$g$ by the identity $S(g) = (\theta g)^{-1}$ of `signedTrace`. Lift $g$ to
$j \in H$; equivariance gives $i(j \cdot y) = g\,i(y)\,g^{-1} = i(x)$, and
injectivity of $i$ gives $j \cdot y = x$, so the two orbits agree.
`Tempered.NilFrame.finite_of_code` turns this into finiteness of the set of
orbits.
