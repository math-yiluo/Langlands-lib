# Local acyclicity passes to retracts of the coefficient sheaf

`Langlands.AlgebraicGeometry.locallyAcyclicRetract.{u}` proves exactly
`Langlands.AlgebraicGeometry.LocallyAcyclicRetractStatement.{u}` of the module
`Langlands.AlgebraicGeometry.EtaleLocalAcyclicityTransport`. Let `G` be a retract of the abelian
étale sheaf `G'` on `X`, through `i : G ⟶ G'` and `r : G' ⟶ G` with `i ≫ r = 𝟙 G`. If
`f : X ⟶ S` is locally acyclic relative to `G'` at a geometric point `x`, then it is locally
acyclic relative to `G` at `x`. The Lean predicate `AlgebraicGeometry.Etale.IsLocallyAcyclicAtRelative`
expresses the sheaf-in-degree-zero case of the Stacks Project definition by requiring an
isomorphism in degree zero and vanishing cohomology in positive degrees. The retract property
follows from these conditions. [Stacks Project, Definition 59.93.1 (Tag 0GJP)](https://stacks.math.columbia.edu/tag/0GJP).

## Naturality of the canonical map

The main ingredient is `localAcyclicityAlpha_naturality`. For a morphism `φ : G ⟶ G'` of abelian
sheaves on `X` and a geometric point `t` of the strict henselization `S_(x ≫ f)`, the square
formed by the canonical maps `localAcyclicityAlpha f x t G` and `localAcyclicityAlpha f x t G'`,
the map of stalks `(Scheme.pointSmallEtale x).sheafFiber.map φ`, and the map of global sections
of the inverse images along
`pullback.fst (localAcyclicityStrictMap f x) t ≫ Scheme.strictHenselizationStructuralMap x`
commutes.

The canonical map is a composite of three maps. The file proves naturality for each one.

1. The restriction from the stalk to the sections over the strict henselization. It is
   characterized by `PointedEtaleSectionCone.IsRestriction`. `sectionCone_sheafFiber_hom_ext`
   shows that two maps out of the stalk agree once they agree on the germs at the objects of
   the initial diagram of the cone. It uses `Functor.Final.isColimitWhiskerEquiv`, as in the
   proof of `PointedEtaleSectionCone.existsUnique_restriction`.
   `sectionCone_restriction_naturality` shows that each restriction map
   `PointedEtaleSectionCone.restriction` is natural. It combines the naturality of the unit of
   `upperStarLowerStarAdjunction`, of the morphism of presheaves underlying an inverse image,
   and of `Sheaf.ΓNatIsoSheafSections`. Together with `toPresheafFiber_naturality` these give
   `sectionCone_isRestriction_naturality`.
2. The pullback map on global sections, `globalSectionsUpperStarMap`. Its naturality,
   `globalSectionsUpperStarMap_naturality_addCommGrp`, uses the same three facts.
3. The map on global sections induced by the inverse of `Etale.upperStarComp`. Naturality
   follows by applying the global-sections functor to the naturality square of that inverse.

The proof pastes the commutative squares using `comp_chain`, `comp_chain₂` and `comp_chain₃`.
It proves these lemmas in an arbitrary category and applies them with `exact`, avoiding
rewrites inside composites on the small étale site.

## Proof of the statement

Fix a geometric point `t` of `S_(x ≫ f)`.

* Degree zero. By naturality, `i` and `r` make `localAcyclicityAlpha f x t G` a retract of
  `localAcyclicityAlpha f x t G'` in the arrow category, because the stalk functor and the
  global sections of the inverse image carry `i ≫ r = 𝟙 G` to identities (`map_retract`). A
  retract of an isomorphism is an isomorphism (`isIso_of_retractArrow`). The inverse is the
  composite of the map induced by `i` on global sections, the inverse of the canonical map for
  `G'`, and the map induced by `r` on stalks.
* Positive degrees. Inverse image, `DerivedCategory.singleFunctor _ 0`, and
  `AlgebraicGeometry.Etale.cohomology` in degree `q` form a functor. It makes the degree-`q`
  cohomology of the restriction of `G` a retract of that of `G'`, and a retract of a zero
  object is zero (`isZero_of_retract`).
