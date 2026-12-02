# Relative local acyclicity under an open immersion of the target

`locallyAcyclicTargetOpenImmersion` proves
`Langlands.AlgebraicGeometry.LocallyAcyclicTargetOpenImmersionStatement`.
For `f : X ⟶ S'`, an open immersion `j : S' ⟶ S`, a geometric point `x` of `X`,
and an abelian étale sheaf `G` on `X`, the condition of local acyclicity
relative to `G` at `x` holds for `f ≫ j` if and only if it holds for `f`.

The local acyclicity condition specializes the derived definition to an
abelian sheaf in degree zero. [Stacks Project, Definition 59.93.1 (Tag 0GJP)](https://stacks.math.columbia.edu/tag/0GJP).

Strict henselization is the spectrum of the étale local ring, computed using
the affine pointed étale neighbourhoods. [Stacks Project, Lemma 59.33.1 (Tag 04HX)](https://stacks.math.columbia.edu/tag/04HX),
[Definition 59.33.2 (Tag 03PS)](https://stacks.math.columbia.edu/tag/03PS).

## Strict henselizations

`exists_strictHenselizationIso_of_isOpenImmersion` compares the strict
henselizations at `y : Spec Ω ⟶ S'` and `s : Spec Ω ⟶ S` with `y ≫ j = s`.
It uses `Scheme.isIso_strictLocalizationMap_of_isOpenImmersion` from
`WeilConjectures.AlgebraicGeometry.Sites.StrictLocalizationOpenImmersion`.
In that proof the structural map of the strict localization at `s` factors
through `S'` because an open subset containing the image of the closed
point contains the images of all its generalizations.

The proof applies `Spec` to `Scheme.smallStrictHenselizationColimitIso` to
compare the coordinate-ring model used by `Etale.localAcyclicityStrictMap`
with the model used by `Scheme.strictLocalizationMap`. The comparison
commutes with the structural maps by
`Scheme.smallStrictHenselizationColimitIso_toBase`. It also preserves the
distinguished geometric points, since the two evaluations in the geometric
point field agree on every coprojection from the small neighbourhood
diagram. The base and point equations identify the transported map with
`Etale.localAcyclicityStrictMap j y` by uniqueness.

For `y = x ≫ f` and `s = x ≫ (f ≫ j)`, write `e` for this isomorphism.
Composing `Etale.localAcyclicityStrictMap f x` with `e.hom` gives a map over
`f ≫ j` that preserves the distinguished geometric points. The same
uniqueness property identifies it with
`Etale.localAcyclicityStrictMap (f ≫ j) x`.

## Transport of the two conditions

`localAcyclicity_iff_of_strictTargetIso` applies to two morphisms from `X`
whose strict target isomorphism identifies their strict-local maps from
`X_(x)`. For a test point `t` on the first strict target it uses `t ≫ e.hom`
on the second, with the same algebraically closed field. The pullback map
with identity legs on `X_(x)` and the spectrum of that field is an
isomorphism between the varieties of vanishing cycles. It commutes with
the first projections to `X_(x)` and their composites to `X`.

The canonical map starts with the same restriction from `G_x` to the
sections of the inverse image of `G` on `X_(x)`. It then pulls sections
back along the first projection and applies the inverse-image composition
isomorphism. The proof cancels this final isomorphism when testing
invertibility. The compatibility of pullback of sections with composition
(`Etale.globalSectionsUpperStarMap_comp'`) and its invertibility along a
scheme isomorphism (`Etale.globalSectionsUpperStarIso`) then identify the
two invertibility conditions.

For positive cohomology, the inverse-image composition isomorphism over
`X` identifies the two pulled-back sheaves after transport along the fibre
isomorphism. Compatibility of derived inverse image with complexes
concentrated in degree zero and
`Etale.upperStarCompRightDerivedGlobalSectionsIso` give isomorphisms on
cohomology, which transport the zero-object condition in each positive
degree. The reverse implication uses the inverse of `e` in the same
argument.
