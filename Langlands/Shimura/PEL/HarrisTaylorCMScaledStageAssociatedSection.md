# The scaled stage pushforward in associated coefficient coordinates

This module rewrites the torsion-stage maps of the scaled analytic coefficient
systems on the complex points of the Harris CM tower in the coordinates of the
associated coefficient sheaves, and computes them point by point on the
finite Betti copies.

For a morphism `a : Z ⟶ Z'` of `(CMScaledLevel D ρ p)ᵒᵖ` and a stage
`i : ℕᵒᵖ`, the module
`Langlands.Shimura.PEL.HarrisTaylorCMIntegralTransportFromStages` defines the
stage map `cmHarrisScaledTopologicalStagePushforward … a i` from the `i`-th
analytic coefficient sheaf on the complex points `Xcl(Z)` of the level of `Z`
to the direct image along the map of complex points of the `i`-th analytic
coefficient sheaf at `Z'`. It is the adjoint of the ordinary-pullback stage
map `cmHarrisScaledTopologicalStagePullback … a` of
`Langlands.Shimura.PEL.HarrisTaylorCMScaledComplexStages`, which is the
canonical comparison `classicalEtalePullbackIso` of the ordinary pullback of an
analytified étale sheaf with the analytified étale inverse image, followed by
the analytified map of the scaled complex coefficient diagram at the arrow
`(a, 𝟙 i)`. The coefficient sheaves are those of Harris–Taylor §III.2: the
reductions modulo `ℓ^i` of the stable lattice, transported along the Hecke
correspondences of the tower.

All three results assume that the map `fC(a) = (complexOver).map smallArrow(a)`
of the complex tower is étale; this instance is supplied by
`cmHarrisScaledComplexBase_etale`.

## Statements

- `cmHarrisScaledTopologicalStagePullback_associated a i` is an identity of
  morphisms of sheaves on `Xcl(Z')`. After the inverse image of the
  identification `eC(Z',i)` of the complex étale coefficient sheaf with the
  sheaf associated with the finite coefficient module on its étale cover
  (`cmHarrisComplexEtaleCoefficientSystemAssociatedIso`), the stage map equals:
  the ordinary pullback of the inverse image of `eC(Z,i)`, then the comparison
  `classicalEtalePullbackIso` at the associated sheaf, then the inverse image
  of the restriction comparison `inverseImageIsoRestriction` followed by the
  sheaf map `sheafMap` of the complex transport datum
  `cmHarrisComplexStageTransportDatum … a.unop i φ`.
- `cmHarrisScaledTopologicalStagePushforward_associated a i O t` is the same
  identity for the direct-image form, evaluated on a section `t` of the `i`-th
  analytic sheaf over an open `O` of `Xcl(Z)`: the image of the transported
  section over the preimage open `pre(a,O)` in the associated coordinates is
  the analytified coefficient map of the transport datum applied to the
  ordinary pullback `TopCat.Sheaf.pullbackOpenSection` of the associated
  section of `t`.
- `cmHarrisScaledTopologicalStagePushforward_sectionValue a i O t j x j0 x0 xc hy hy'`
  evaluates on the Betti copies through the section isomorphism
  `cmHarrisTopologicalCoefficientSectionProductIso`. Let `x` be a point of the
  `i`-th fine Betti level of `Z'` over the `j`-th copy of the preimage open,
  `x0` a point of the `i`-th fine Betti level of `Z` over the `j0`-th copy of
  `O`, and `xc` a point of the complex points of the common cover of the
  transport datum. Suppose that the first coordinate of the cover point
  `(cmHarrisCoefficientOpenProductHomeomorph … pre(a,O) i).symm ⟨j, x⟩` is the
  image of `xc` under the target map of the datum (`hy`), and that the first
  coordinate of `(cmHarrisCoefficientOpenProductHomeomorph … O i).symm ⟨j0, x0⟩`
  is the image of `xc` under the source map
  `classicalTransportSourceOver (fC(a)) R (dC(a,i))` (`hy'`). Then the value at
  `x` of the `j`-th component of the transported section is the coefficient
  map `(dC(a,i)).coefficient` applied to the value at `x0` of the `j0`-th
  component of `t`.

## Proof

For the morphism identity, the definitional form of the stage map has
identity morphisms around the comparison and the diagram map; removing them
(by `Functor.map_id`) leaves the comparison followed by the inverse image of
the diagram map. The fixed-stage diagram map is rewritten in associated
coordinates by `cmHarrisScaledComplexCoefficientDiagram_fixedStage_associated`,
and naturality of `classicalEtalePullbackIso` with respect to `eC(Z,i)`
finishes the proof.

For the direct-image form, the stage pushforward is the unit of the
pullback–pushforward adjunction followed by the direct image of the pullback
stage map (`Adjunction.homEquiv_unit`). Composing with the morphism identity
above and with the naturality of the unit, and evaluating on `t` over `O`,
gives the statement after `TopCat.Sheaf.pullbackOpenSection_eq_unit`.

For the pointwise value, both sides are expanded by
`cmHarrisTopologicalCoefficientSectionProductIso_hom_apply` (module
`Langlands.Shimura.PEL.HarrisTaylorCMTopologicalSectionValue`), the transported
section is rewritten by the direct-image form, and the resulting identity of
values of locally constant associated sections is
`classicalEtalePullback_associated_value` (module
`Langlands.Cohomology.ArtinComparison.ClassicalEtalePullbackAssociatedValue`),
applied with the hypotheses `hy` and `hy'`.
