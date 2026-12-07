# Torsion stage transport of integral Betti sections

This module proves `CMHarrisStageSectionTransportStatement` of
`Langlands.Shimura.PEL.HarrisTaylorCMIntegralTransportFromStages`: on sections
of the integral analytic coefficient sheaf (the limit of the torsion systems
`cmHarrisComplexTopologicalCoefficientSystem`), each torsion-stage transporter
of the scaled complex tower agrees, copy by copy of the complex uniformization,
with the reduction modulo `ℓ^i` of the integral Betti transporter.

In Harris–Taylor §III.2 the `ℓ`-adic coefficient sheaves on the tower are the
inverse limits of the sheaves attached to the reductions of the stable lattice,
and the Hecke correspondences act on them by the transport of the lattice along
the level-changing maps. On the complex points, the Betti description of the
same sheaves, as locally constant sheaves of equivariant functions on the
adelic domain `C.Domain × G(𝔸_f)`, gives the transport as precomposition with
the right translation `(z, g) ↦ (z, g a)` scaled by `ℓ^e`, with `e` the
difference of the scales. The theorem states that the two descriptions of the
transport agree at every finite stage.

## Statements

The notation is that of the module
`Langlands.Shimura.PEL.HarrisTaylorCMIntegralTransportFromStages`. Fix
`a : Z ⟶ Z'` in `(CMScaledLevel D ρ p)ᵒᵖ` and a stage `i : ℕᵒᵖ`; write `N` for
the common fine level `cmScaledTransportLevel D p ρ a.unop i.unop i.unop`,
`bH(V)` for the uniformization `CMHarrisComplexUniformization.baseChangedHomeomorph`
at a level `V`, `homeo(Z,i)` for `cmHarrisComplexCoefficientCoverHomeomorph` (the
uniformized coordinates of the complex coefficient cover at stage `i`), and
`cpt(a,i)` for the homeomorphism of complex points induced by the isomorphism
`cmHarrisComplexStageCommonCoverIso` between the complex points of the level `N`
and the common cover of the transport datum `cmHarrisComplexStageTransportDatum`.

- `cmHarrisComplexCoefficientCoverHomeomorph_levelPoint Z i z`: for a complex
  point `z` of the `i`-th fine coefficient level, its image in the coefficient
  cover under `cmHarrisComplexCoefficientCoverLevelIso` has uniformized
  coordinates `bH z`.
- `cmHarrisComplexStageCommonCover_target_coordinates a i w`: for a complex
  point `w` of `N`, the uniformized coordinates of the target-map image of
  `cpt(a,i) w` are `Prod.map id τ (bH(N) w)`, where `τ` is the map of the
  complex quotient tower along the inclusion of `N` into the `i`-th coefficient
  level of `Z'`.
- `cmHarrisComplexStageCommonCover_source_coordinates a i w`: the same for the
  source map `classicalTransportSourceOver`, with `τ` the map of the quotient
  tower along the restricted transporter `smallCMTransporterRestrict` from `N`
  into the `i`-th coefficient level of `Z`. It assumes the complex tower map of
  `a` is étale.
- `cmHarrisStageSectionTransport`: the proposition
  `CMHarrisStageSectionTransportStatement D C … q p ρ u existence geometry hRigid`.
  For every `a`, open `O` of the complex points of the level of `Z`, stage `i`,
  integral section `s` over `O` and copy `j`, the `j`-th component of the image
  under `cmHarrisTopologicalCoefficientSectionProductIso` of the stage transport
  of the `i`-th projection of `s` equals the reduction
  `cmHarrisBettiLatticeReduce` of the integral Betti pullback
  `cmHarrisScaledIntegralBettiComponentPullback a O j` of the `j`-th component
  of `s` under `cmHarrisTopologicalIntegralSectionsIso`.

## Proof

The coordinate lemmas compose the defining identities
`cmHarrisComplexStageCommonCoverIso_toTarget` and
`cmHarrisComplexStageCommonCoverIso_toSourcePost` (which express the target and
source maps through the complex tower maps of the inclusion and of the
restricted transporter) with
`cmHarrisComplexCoefficientCoverHomeomorph_levelPoint` and the naturality
`CMHarrisComplexUniformization.baseChangedHomeomorph_map` of the uniformization.

For the theorem, both sides are equivariant sections on the fine Betti level,
and by `cmHarrisBettiCoefficientSections_ext` it suffices to compare them at
the image `xQ` of an adelic representative `x` of a point of the `j`-th copy
of the preimage open. Put

- `x'`, the right translate of `x` by the element of the level-changing arrow
  (`cmHarrisBettiPreimageTransportLift`), a representative over the `j`-th copy
  of `O`, and `x0` its image in the `i`-th fine Betti level of `Z`;
- `w = bH(N).symm (j, q_N x)` with `q_N` the projection to the complex points of
  `N`, and the common-cover point `cpt(a,i) w`.

The coordinate lemmas, `cmHarrisCoefficientOpenProductHomeomorph_fst`,
`cmHarrisComplexPointTower_inclusion_projection` and
`cmHarrisComplexProjection_transportLift` show that `xQ` and `x0` lie under the
target and source images of this common-cover point, which are the hypotheses
of `cmHarrisScaledTopologicalStagePushforward_sectionValue` (module
`Langlands.Shimura.PEL.HarrisTaylorCMScaledStageAssociatedSection`). That theorem
turns the left side into the torsion coefficient map of the transport datum,
which is `cmHarrisTorsionTransport`, applied to the value of the `i`-th
projection of `s` at `x0`. By `cmHarrisTopologicalIntegralSectionsIso_proj`
this projection is the lattice reduction of the integral component, and
`cmHarrisBettiLatticeReduce_apply` evaluates both sides as residues of
relative lattice values. After `cmHarrisTorsionTransport_mk` it remains to
compare the lattice transport `cmHarrisLatticeTransport` of the relative value
at `x'` with the relative value of the Betti pullback at `x`; in the Betti
frame at the finite-adelic coordinate of `x` both are `ℓ^e` times the value of
the integral section at `x'`, by `cmHarrisIntegralFrame_transport_coe`.

The module declares a local topology on the complex points of the levels of the
complex tower (the topology `schemePointTopology` used by the uniformization),
so that the inverse of the uniformization can be applied to adelic points.
