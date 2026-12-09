# Comparison of the normal and point-count Hecke frame lifts

The generic comparison uses a rational level \(T\) below the hyperspecial
product at the common fine Hecke level.
`cmHarrisPointCountHeckeRefinementChart` takes a chart lifted to \(T\) to an
étale chart on the point-count model at that fine level. Over the Hecke
intersection its structural map factors through the generic normal
refinement, by naturality of the point-count generic inclusion.

For a scaled leg from the normal refinement to the base level, suppose that
the product of the fine tame arrow has the same translating element as the
scaled leg. The point-count lift and the normal source lift then give the
same map of schemes to the single-place cover on the conjugate trait.
`cmHarrisPointCountHeckeGenericChart_lift_projection` computes both maps as the
chart followed by the inclusion at the common fine level and the represented
fine tame arrow.
