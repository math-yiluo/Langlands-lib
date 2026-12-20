# Invariant sums in the split central lattice

This is a refinement of the centrality argument in AGIKMS §1.7, Lemma 1.7.1,
and Appendix A.6, p. 153. It concerns the absolute coroot lattice calculation
before evaluating at $-1$. It also applies to subsets selected by restriction of
the absolute coroots to dual weights.

Use three standard levels $L,M,N$ and composable based relative maps $a,b$
as in `TitsLevi`. Let $R$ be the finite set of positive coroots sent negative
by $a$ and positive by $ba$, in the source convention of `TitsMatrix`.
`L.Symmetry a b g` imposes three conditions on a signed permutation $g$.
It fixes the split central lattice of $L$ pointwise, sends the absolute
coroot system into itself, and maps $R$ onto $R$. No requirement that $g$
be a Weyl element is imposed, so the Galois action is allowed.

`Langlands.Endoscopy.ClassicalTits.InvarianceStatement` asserts that the
Galois generator of $L$ is such a symmetry and that each positive coroot $r$
of $L$ has a reflection which is such a symmetry. Here `Reflects r s` means
$r\ne 0$ and
$$
(r,r)(x-sx)=2(r,x)r
$$
for every integral vector $x$, with the ordinary coordinate dot product.
The statement also asserts that for **any** finite set of lattice vectors
preserved by all these symmetries, meaning all $g$ satisfying `L.Symmetry a b g`,
its sum lies in `L.splitCenter`.

The reason for using reflections is that they fix a sum precisely when it
is perpendicular to their normal vectors. For the set $R$ itself, the sign
at each stage of a path can be read from pairing with the corresponding
dominant level outside that Levi's coroots. Reflections in the source Levi
transport to reflections in the other two Levis and preserve these pairings.
This is the lattice mechanism behind the refinement. The additional
component condition `FullRelative` is unnecessary for this statement.
