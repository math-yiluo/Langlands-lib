# Gluing on a marked curve and change of coefficients

Let $X$ be smooth of relative dimension one and separated over a perfect
field $k$. Fix a finite set of closed points and a coordinate at each
point as in `FamilyDiscPatch`. Assume `CartierDiagramStatement` to obtain
the map from the punctures to the complement and the Cartier patch
conditions in each family.

For a commutative $k$-algebra $A$, let $G$ be affine, flat and locally of
finite presentation over $X_A$. `torsorGluing` is the equivalence from
fppf $G$-torsors on $X_A$ to torsors on the complement and on the
disjoint union of the discs, identified over the disjoint union of the
punctures. For a $G$-scheme $Z$ affine over $X_A$, `pairGluing` adds an
equivariant map to $Z$ on the global side and matching equivariant maps
on the two pieces. Both functors are restriction. Their inverses glue
objects and isomorphisms.

These are specializations of `torsorEquivalence` and `pairsEquivalence`
in `FamilyDiscChange`. The inputs `cartierPatchingStatement` and
`cartierSectionStatement` give torsor patching and bijectivity on
equivariant maps respectively.

For any $A\to B$, `torsorGluingIso` and `pairGluingIso` compare pullback
of a glued object with gluing after changing coefficients on the patch.
They are natural isomorphisms of functors, so the comparisons commute
with isomorphisms of the gluing data. The proof applies
`Patch.BaseChange.glueIso` and `Patch.BaseChange.gluePairsIso` to the
refinement `FamilyDisc.change`, using stability of the group and target
conditions under base change. On each disc the refinement uses the map
induced by changing power series coefficients from $k(x)\otimes_k A$
to $k(x)\otimes_k B$. It requires no tensor product formula for
completed rings.
