# Relative volumes in Levi descent

`leviTriangle` proves `LeviTriangleStatement`, the change of indices in
Mœglin–Waldspurger II.1.7(5) and X.4.2, p. 1185.

Write $v(A,B)$ for the measure factor with target $A+B$.
`LeviTriangle.volume_assoc` extends `measureFactor_assoc`, the rebracketing
identity for direct sums proved in
`Langlands.Stabilization.Local.WeightedCharacters.DecompositionProof`, to
arbitrary sums.
If $A,B,C$ are not in direct sum, neither bracketing can be direct at both
steps, by modularity. The characterization `measureFactor_ne_zero_iff`
therefore gives zero for both products. For $X\subset K^\perp$,
`volume_orthogonal` gives $v(K,X)=1$: the dimensions add since
$K\cap X=0$, and `gramVolume_sumElim_of_orthogonal` (from
`Langlands.LinearAlgebra.GMFamilyCentralSlice`) multiplies the Gram volumes
of the two orthonormal bases. Each Gram matrix is the identity.

In `relative_volume`, let $K\subset L$, $P=M+K$,
$X=K^\perp\cap P$ and $Y=K^\perp\cap L$. Orthogonal projection gives
$P=K+X$ and $L=K+Y$. Hence $M+L=K+(X+Y)$, and intersecting with $K^\perp$
gives $X+Y$ by modularity. Rebracketing $(M,K,Y)$ and $(K,X,Y)$ now gives

$$
v(M,K)v(P,Y)=v(K,Y)v(M,L)=v(M,L),\qquad
v(P,Y)=v(K,X)v(P,Y)=v(X,Y)v(K,X+Y)=v(X,Y).
$$

Combining the two, with $X+Y=K^\perp\cap(M+L)$ as the target of $v(X,Y)$,
gives $v(M,K)\,v(X,Y)=v(M,L)$, which is `relative_volume`, without dividing
by a possibly zero factor.

`product` enforces the index conditions. When $k\le l$ and $p=m\vee k$,
one has $p\vee l=m\vee l$. Only when this join equals $g$ do we need the
volume identity, applied using preservation of joins. Finally the sum over
$p$ evaluates at the single possible index, or vanishes for $k\nleq l$.
