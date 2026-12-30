# Inner normalization of the geometric Levi embedding on root vectors

`LeviPinnedTransportStatement` concerns a twisted Levi over a field $F$
with adapted pinning and given Levi and ambient pinning data. Their
maximal tori and inclusions are defined over $F$, while the chambers and
root vectors may be geometric. The ambient group is locally of finite
type over $F$.

After extension to an algebraic closure, one can conjugate the Levi
inclusion by a geometric point $x$ to obtain a map $j$ compatible with
an isomorphism $s$ of the pinned tori inducing the specified cocharacter
transport `p.push d q`. The condition `IsPinnedLeviMap` requires $j$
to induce $s$ on the embedded tori and its differential to send each
simple root vector to the corresponding ambient simple root vector.
The Levi simple roots are transported to ambient simple roots by
composition with $s^{-1}$.

The condition also gives a restriction criterion. If an automorphism of
the Levi intertwines with a pinned ambient automorphism under $j$, and
it agrees on the torus with a given pinned Levi automorphism, then it
equals that pinned Levi automorphism.

This is a normalization for the twisted Levi comparison in Mœglin and
Waldspurger, volume 1, I.3.1 and I.3.3, p. 60 following (1). It provides
the control on pinned automorphisms needed when comparing twisted origins.
