# Reflections on a subtorus with toral centralizer

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.2,
pp. 147–148, the torus for the barred group is identified with the
neutral fixed torus in the original group. It enters the comparison
of cocharacters in §5.3, p. 151. The following normalizer argument
supplies the reflection actions used in
[DiagramReflectionLift](DiagramReflectionLift.md) for such a comparison.

Let $q,p$ be split pinnings of two affine groups over the same field.
Suppose a group morphism $i$ carries the first pinned torus into the
second by $f$, and the centralizer of the composite of $f$ with the
second inclusion is exactly the second torus, as subgroup functors.
Then `exists_weyl` gives, for each root $j$ of $q$, an element of the
Weyl group of $p$ inducing the corresponding reflection along $f_*$.

Indeed, the root datum of $q$ supplies a normalizing point inducing
the reflection on characters. Its image normalizes the centralizer
of the image of $f$. The ambient normalizer lemma of
[DiagramWeylMoveProof](DiagramWeylMoveProof.md) therefore gives a
torus automorphism in the ambient group whose composite
with $f$ agrees with $f$ after the first automorphism. The Weyl
comparison for $p$ realizes its action on characters by a Weyl element.
For either torus the character action is pullback by the inverse.
Invariance of the lattice pairing and perfectness identify the
forward cocharacter action with the inverse of `coweightEquiv`.
The reflection on cocharacters is involutive, giving the desired
identity on the integral lattices.

`ofGeometry` takes root datum isomorphisms from the two geometric
data to the two data of the diagram. It assumes that the map `C.g`
agrees with $f_*$ in these coordinates. Transport the root index
back to $q$, choose the Weyl element just obtained and conjugate it
by the ambient identification. Compatibility of coreflections with
the first identification proves the lift identity. This constructs
`DiagramReflectionLift C` without any choice of a Weyl group
homomorphism or any Galois equivariance of the identifications.
