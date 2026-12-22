# The global splitting invariant and its image at a place

The definitions in `Langlands.Endoscopy.TransferFactor.Global` follow
Langlands and Shelstad, *On the definition of transfer factors*,
`langlands-shelstad-1987-definition-transfer-factors`, SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
§§2.3.5, 3.2 and 6.4.

Fix a number field $F$ and an algebraic closure $K$. For a maximal torus
$T$ and its preimage $T_{sc}$ in the simply connected cover,
`IsGlobalSplittingInvariant` specializes `TransferFactor.IsSplittingClass`
to $F,K$. It requires a rational splitting of the cover, global $a$-data
on the roots of $T$, a transport of those data along $T_{sc}\to T$, and
the splitting invariant condition for the resulting class
$\lambda(T_{sc})\in H^1(F,T_{sc})$.

For each place $v$ choose an embedding $i:K\hookrightarrow\overline{F_v}$
over $F$. For a commutative group scheme $S$, `localTorus` is its base
change to $F_v$. The map `localTorusMap` applies $i$ to geometric points
and uses the base change equivalence. Equivariance follows by naturality
of the equivalence and $i\circ\sigma|_K=\sigma\circ i$. Thus
`localTorusCocycle` sends $z$ to $\sigma\mapsto i_*(z(\sigma|_K))$.
`localTorusClass` descends this map to cohomology by transporting the
point giving a coboundary. Continuity of restriction of Galois elements
preserves local constancy of representatives, giving `localizeTorusH1`.

`IsSplittingImage` says that a class over $F_v$ arises this way from the
global splitting invariant. This describes the image side of §2.3.5.
The identification there with computation from the localized splitting
and $a$-data uses equality of the elements $m(\sigma_T)$ and is separate
from the construction of the map.
