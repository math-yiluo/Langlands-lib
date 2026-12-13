# Local Tate frames under an isomorphism of local fields

A frame can be expressed using a completion of the rational numbers on
the coordinate side and a $p$-adic field on the Tate side. The argument
uses only an isomorphism $u:L\simeq M$ of rational algebras between the
two fields and a rational linear equivalence
$c:L\otimes_{\mathbb Q}A\simeq V$ with $c(lx)=u(l)c(x)$.
`localTateFrame` precomposes $c$ with the inverse of $u\otimes 1$.
The scalar compatibility makes this an $M$-linear equivalence. If an
operator corresponds to right multiplication by a similitude $a$ in $c$,
then in the new frame it corresponds to the point obtained by applying $u$
to the coordinates of $a$.

`AlgebraicRepresentation.isWeilNumber_of_filteredTateFrame_equiv` uses
this construction for two operators $T,H$ and respective similitudes
$a,b$ of multipliers $q,1$ with $q>1$. Suppose $b$ acts trivially on the
coefficient space, the representation has rational scalar weight $w$,
and $T^d,H-1$ have a square-zero filtration for $d>0$ with semiabelian
weights for $q^d$ on the complex extension of its kernel. Under the
simplicity and finiteness hypotheses of `TateFrameFilteredWeight`,
the complex coefficient eigenvalues of $a$ have weight $w$ for $q$.

To see this, compose the map from $L$ into the coefficient field with
$u^{-1}$. Functoriality of points recovers both original coefficient
actions. Induction on powers gives the frame equation for $T^d$, and
multiplicativity gives the multiplier $q^d$. Apply the local filtered
weight criterion over $M$ using the compatible complex embedding.
