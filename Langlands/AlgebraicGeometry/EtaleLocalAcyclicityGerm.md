# The strict-local germ in the local acyclicity map

Let `f : X ⟶ S` be a morphism, `x` a geometric point of `X` and `G` an abelian
étale sheaf on `X`. For a geometric point `t` of the strict henselization of
`S` at `x ≫ f`, the theorem
`AlgebraicGeometry.Etale.isIso_localAcyclicityAlpha_iff_isIso_globalSectionsUpperStarMap`
expresses the degree-zero local acyclicity test as invertibility of pullback
on sections from the strict henselization of `X` at `x` to the variety of
vanishing cycles. The coefficients on the strict henselization are the
inverse image of `G` along its structural map.
[Stacks Project, Definition 59.93.1 (0GJP)](https://stacks.math.columbia.edu/tag/0GJP).

`strictHenselizationLocalStructure` gives a strictly henselian local ring for
the strict henselization. The evaluation at `x` factors through a surjection
onto the separable closure of the residue field and the inclusion into the
geometric point's field. Locality of the evaluation places the lifted
geometric point over the closed point. At this lift,
`strictlyHenselianSections_geometricStalk_isIso` identifies sections with the
geometric stalk, and `PointedEtaleSectionCone.isIso_restriction` identifies the
restriction from the original stalk with an isomorphism. The compatibility
required by the cone follows from the equations for
`strictHenselizationRingPointEvaluation` on the pointed étale neighbourhoods.
[Stacks Project, Lemma 59.55.1 (03QO)](https://stacks.math.columbia.edu/tag/03QO),
[Lemma 59.36.2 (03Q1), part (3)](https://stacks.math.columbia.edu/tag/03Q1).

`localAcyclicityAlpha` is the composite of this restriction, pullback on
sections along the projection from the variety of vanishing cycles, and the
coefficient isomorphism from `upperStarComp`. Cancelling the first and last
isomorphisms gives the stated test.
