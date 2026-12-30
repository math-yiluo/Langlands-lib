# Frames in a regular field fibre of a Picard twist

The construction combines simple transitivity from `RegularFrameAction`
with the quotient description of a twist from `TorsorTwist`. It provides
coordinates for frames at a regular mark in a product of a Higgs fibre
with a Picard groupoid.

On a test $W$ over the curve family fix a value $l$ of the field with
the prescribed characteristic. The functor `fieldFrames` takes a Higgs
pair to the points of its bundle over $W$ with lifted field $l$. A
morphism acts by its underlying bundle map.

Fix such a point $p$ of $P$, with field in an open on which the
stabilizer evaluation is regular. For a centralizer torsor $R$,
`twistFrameChart` identifies sections of $R$ over $W$ with frames of the
twist of $P$ by $R$ having field $l$. It sends $r$ to the quotient
representative $[r,p]$. Two representatives $[r,p]$ and $[s,p]$ coincide
only if a centralizer element carrying $r$ to $s$ fixes $p$. By
`existsUnique_translate` this element is the identity, giving
`rep_injective_left`.

For existence, first suppose a section $r$ of $R$ is available. With
this choice, every point of the twist is $[r,q]$ for some $q$. If its
field is $l$, there is a centralizer element $j$ translating $p$ to $q$.
Diagonal invariance gives $[r,q]=[j^{-1}r,p]$. In general, pull back to
the product of the total space of $R$ with $W$ over the curve family.
The first projection supplies the needed section there. Regularity
persists under further pullback, so uniqueness makes the local section
agree on any two tests over the same point of $W$. In `rep_exists_left`,
effective epimorphism descent along the second projection gives the
section over $W$ and verifies its image after pullback.
