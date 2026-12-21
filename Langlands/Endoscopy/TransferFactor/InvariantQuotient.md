# The quotient torus for the relative invariant

`Langlands.Endoscopy.TransferFactor.IsInvariantQuotient` specifies the torus $U$
of Langlands and Shelstad, *On the definition of transfer factors*, §3.4,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.

Use the predicate over a local or global field $F$ of characteristic zero with
$K=\overline F$, $C=G^*_{sc}$ and the inclusions $i:T_{sc}\to C$ and
$j:\bar T_{sc}\to C$ of the two preimage tori. Its arguments `left` and `right`
are $F$-maps $l:T_{sc}\to U$ and $r:\bar T_{sc}\to U$. The conditions are
that $U$ is a torus, that $(x,y)\mapsto l(x)r(y)$ surjects on $K$-points, and
that its kernel consists of precisely those pairs with
$$i(x)=z^{-1},\qquad j(y)=z,\qquad z\in Z(C(K)).$$
Both tori contain the center. In this setting the sequence on geometric points
specifies the quotient by the antidiagonal center in §3.4, since in
characteristic zero the algebraic groups and kernels are reduced. The predicate
is written with arbitrary field extension and maps as inputs, so its literal
conditions always concern those maps and that field of points.
