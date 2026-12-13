# Comparison of perfect forms on the regular module

The comparison of the reference pairing and the prescribed PEL pairing in
Kottwitz, *Points on some Shimura varieties over finite fields* (1992),
§18, Lemma 18.1, pp. 439–440, leads to a linear algebra problem over the
away adeles. This module gives the underlying argument over a general
commutative ring.

For perfect bilinear forms $B,H$ on an algebra $A$, define $T$ by
$B(Tx,y)=H(x,y)$ using their equivalences to the dual. If every left
multiplication has a common adjoint for the two forms, moving that
multiplication to the second argument proves $T(ax)=aT(x)$. Hence $T$ is
right multiplication by $d=T(1)$, with inverse given by $T^{-1}(1)$.
`comparisonUnit` records this unit. The same calculation for any right
multiplication with a common adjoint shows that it commutes with $d$.
When both forms are alternating, interchanging arguments gives
$B(x,yd)=H(x,y)$ as well. Perfection then identifies any right multiplier
adjoint to $d$ with $d$ itself.

`perfect_baseChange` supplies perfection for a scalar extension of a
nondegenerate form on a finite-dimensional vector space. On pure tensors,
the induced map to the dual agrees with the scalar extension of the
original duality followed by the canonical comparison of duals.
