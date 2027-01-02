# From a projector estimate to a leading matrix

`LeadingProductStatement` is the matrix calculation connecting
`ParabolicProjectorStatement` to the hypothesis `HasLeadingMatrix` of
`NormBoundaryStatement`. In applications to Waldspurger 1995, V.2–5,
$T=BS$ separates a bounded factor from a split torus factor, and $X,Y$
come from two conjugators. The calculation uses only ultrametric matrices.
Write $N$ for the maximum entry norm and $s$ for `meanLogDet`. Define
`normalizedLog` by $h(X,a)=\log |a|-s(X)$.

Suppose $P$ is a nonzero idempotent, $r\ne0$, $D,g\ge0$, and
$N(S-rP)\le |r|\exp(D-g)$. Assume the norms of $B$ and its inverse are at
most $\exp D$. Then

$$
 N(T)\le |r| N(P)\exp(2D).
$$

Suppose also that $X,Y$ and their inverses satisfy the same bounds as $B$,
that $k,l$ and their inverses have entries of norm at most one, and that

$$
 XP=a kP,\qquad PY=b Pl,\qquad BP=cP.
$$

Set

$$
 H=\log N(P)+h(X,a)+h(B,c)+h(S,r)+h(Y,b),\qquad L=H+s(XTY).
$$

Then $N(T)\le\exp(L+5D)$ and `HasLeadingMatrix` holds for $(X,T,Y)$ with
logarithmic leading size $L$ and logarithmic error bound $L+5D-g$. Whenever
$g>7D$, the projective height of $XTY$ equals $H$ exactly. The constants
account for losses from the correction and the outside matrices.
