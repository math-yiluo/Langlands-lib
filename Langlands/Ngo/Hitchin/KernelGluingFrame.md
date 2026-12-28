# The canonical section above a given point

Let $G$ act on $Z$ over a scheme $S$, let $z$ be a section of $Z$ over $S$, and let $F=(P,a)$ be a pair over $X'\to S$. For a map $q:D\to X'$, `IsCanonical z F q v` requires a map $v:D\to P$ over $q$ whose image under $a$, projected to $Z$, is the pullback of $z$.

Assume the orbit map at $z$ becomes invertible over $D$, with the flatness and local finite presentation hypotheses of [KernelGluingThin](KernelGluingThin.md). The equivariant map of the restricted pair is then an isomorphism by `fiber_isIso_a`. In `exists_canonical` its inverse sends the pulled back point to a section of the restricted torsor. Projecting this section to $P$ gives $v$. The pullback squares and `pullbackPoint_fst` verify the two conditions.

For `canonical_unique`, lift both proposed maps to sections of the restricted torsor. Their images in the pullback of $Z$ agree on both projections by the canonical section conditions. Cancelling the isomorphism and projecting to $P$ gives equality. Taking $D$ to be a punctured disc and $z$ the unit supplies the frame used in [KernelGluingLocal](KernelGluingLocal.md).
