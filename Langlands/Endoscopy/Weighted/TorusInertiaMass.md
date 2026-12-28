# The torsion term in a ratio of compact orders

The comparison of torus measures in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §4.4, pp. 144–146, motivates isolating the factor
left by an isogeny when maximal compact subgroups have mass one. The following
calculation derives this factor from the character formula for the compact
order. It applies to a product isogeny of geometric character lattices over a
nonarchimedean local field.

Write \(q\) for the residue cardinality and let \(\phi\) lift arithmetic
Frobenius. For a torus \(T\), let \(c(T)\) be `LieSumData.compactOrder`
and set
\[
 d(T)=|\ker(\phi-q:X^*(T)_I\longrightarrow X^*(T)_I)|.
\]
Here \(I\) is absolute inertia and the subscript denotes coinvariants.
`torsionOrder` implements \(d\). The finite period \(m>0\) of \(\phi\)
on the lattice implies that \(q^m-1\) kills the kernel, so it is finite and
its order is positive. When inertia acts trivially, the identity of the
lattice descends to a retraction of the quotient map. The lattice is free,
so the same annihilator forces every kernel element to vanish. This proves
`torsionOrder_one`.

By `compactOrder_eq` and `cokernelEquiv` the order of the cokernel is
\(c(T)\). Thus `arithmetic_ratio` identifies the kernel to cokernel ratio
with \(d(T)/c(T)\). Let `ProductIsogeny` give equivariant integral maps
between \(X^*(T)\) and \(X^*(Z)\oplus X^*(W)\) whose composites are the
same positive multiple of the identity. Applying `ProductIsogeny.ratio`
and clearing the positive denominators gives `order_identity`
\[
 c(T)d(Z)d(W)=d(T)c(Z)c(W).
\]
`order_ratio` recasts this equality over \(\mathbb C\) in the orientation
used for a twist weight, \(c(T)/(c(Z)c(W))=d(T)/(d(Z)d(W))\). The product
maps are explicit hypotheses. The calculation permits ramification of each
of the three tori.
