# Patching torsors equipped with equivariant maps

For a group scheme $G$ acting on $Z$ over $S$, `SectionPatch G Z i j`
is the groupoid of torsor patches with a matching pair of equivariant maps
to the restrictions of $Z$. Its morphisms are arrows of the underlying
patches which preserve both maps. The inverse preserves the sections
by the composition and identity laws of `Patch.Section.precomp`.
`SectionPatch.forget` is faithful.

`QuotientObject.restrictPatch` restricts a global torsor and its map
to a `SectionPatch`. The identity and composition laws follow from those
for the torsor restriction. Naturality of restriction on equivariant maps
gives the compatibility condition for each restricted arrow.

The internal reduction `QuotientObject.restrictPatch_isEquivalence`
combines two hypotheses for the given diagram. The first says that the
restriction functor on torsors is an equivalence. The second says that
restriction of equivariant maps on each global torsor is bijective.

* Faithfulness follows from faithfulness on the underlying torsors.
* For fullness, lift the given pair of arrows by fullness on torsors.
  The lifted arrow preserves the global map by naturality and injectivity
  of restriction on that torsor.
* For essential surjectivity, realize the underlying patch by a torsor
  and pull the matching sections back along the realizing isomorphism.
  Surjectivity on that torsor provides a global map. Its defining equality
  makes the realizing isomorphism an isomorphism with sections.

`QuotientObject.restrictPatch_cartier` applies the reduction to an
`IsCartierPatch` with $G$ flat, affine and locally of finite presentation
and $Z$ affine over $S$. Its explicit premises are `CartierPatchingStatement`
and `CartierSectionStatement`.
