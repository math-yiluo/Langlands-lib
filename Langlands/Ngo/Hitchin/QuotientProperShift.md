# Proper shifts and schemes of isomorphisms

The residual quotient in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 4.15.1, pp. 85–86, involves simultaneous local
actions and translations on the global Picard factor. The following
criterion for properness of its diagonal fibres is derived from the
translation law. It applies when a group scheme is used for the framed
global factor and the combined shift to that group is proper.

For a group scheme $G$ acting on $Z$ over $S$ and a group scheme $H$,
`ProperShift` consists of a proper map $s:G\to H$, a map $p:Z\to H$ and
the law

$$ p(g\cdot z)=s(g)p(z) $$

on all test schemes. No separate homomorphism condition on $s$ is needed.
`pull` preserves this data by base change, using the product comparison
for the pulled-back action and for multiplication.

Suppose $G$ is affine over $S$. Given a quotient object with underlying
left torsor $P$ and equivariant map $a:P\to Z$, put $b=p\circ a$.
Over the fpqc cover $P\to S$, the map $b$ becomes, via the torsor
isomorphism $G\times P\to P\times P$, the map
$(g,t)\mapsto (s(g)b(t),t)$. This factors as a base change of $s$
followed by a translation isomorphism. Thus $b$ is proper by fpqc descent
(`proper_projection`). If $Z$ is separated over $S$, then $p$ is
separated, so $a$ itself is proper (`proper_target`).

For two objects $A,B$ over an arbitrary test $X$, pull back along the
torsor of $A$. The local description `QuotientObject.Diagonal.localModel`
identifies the isomorphism scheme there with the pullback of the target
map of $B$ along the target map of $A$. The preceding argument over $X$
makes this pullback proper. A second fpqc descent proves `proper_diagonal`
for every scheme representing the isomorphism presheaf over $X$.
