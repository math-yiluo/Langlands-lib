# Restriction and open equality of Picard component assignments

`picardFamilyComponents` proves `PicardFamilyComponentsStatement` for the
assignments defined in `PicardFamilyComponents` and motivated by Ngô §5.5.
The proof uses `rigidifiedComponents` to compare components on geometric
fibres. It works over an arbitrary base, with affineness assumed only for the
specialized centralizers in the statement.

## Restriction

Let $P$ be a torsor on the test curve over $U$. For a map $f\colon V\to U$
of étale tests, reindex $P$ along the induced map of curves. At any geometric
lift $t$ to $V$, `FppfTorsor.reindexComp` identifies the iterated pullback
with the pullback along the composite to $U$. The isomorphic torsors give
equal classes by `picardClass_iso`. This proves `PicardFamily.stable` and
also supplies the comparison `reindex_class` on arbitrary tests used below.

## Comparing points of a smooth group scheme

For two points $r,s$ of a smooth group scheme $G$ over the same test $V$,
`open_comparison` takes the inverse image under $s^{-1}r$ of the open
relative identity subgroup given by `RelativeIdentityComponent.smoothStructure`.
Over each geometric point, the subgroup pulls back to a representative of
the relative identity component by `IsRelativeIdentityComponent.baseChange`.
Its image is the connected component of the unit by
`RelativeIdentityComponent.range_eq_connectedComponent`.

The comparison uses `pullbackSymmetry` to place the two classifying points
in the fibre with the factor order of the base-changed group scheme.
`baseChangePointsEquiv` preserves multiplication, and translation by the
inverse of the second point permutes the connected components. Thus the
two points lie in the same component exactly when their difference lies
in the identity component. This argument uses no affineness of $G$.

## Frames and descent

For torsors $P,Q$ over $U$, restrict each to the mark and take the fibre
product of these restrictions over $U$. Its projection $f\colon V\to U$
is flat, locally of finite presentation and surjective by base change and
composition. The two projections give frames for the reindexed torsors by
`testMark_natural` and the pullback equivalence on torsor points.

Apply the smooth group comparison to the two classifying maps over $V$.
By `RigidifiedRepresentation.point_natural`, their specializations classify
the restricted framed torsors. The bijection in `RigidifiedComponentsStatement`
identifies equality of their components with equality of the unframed
Picard classes. By `reindex_class`, the resulting open $W\subseteq V$
tests the original assignments after composition with $f$.

Finally, `descend` takes the image of $W$ in $U$, which is open by flatness
and local finite presentation. Every geometric lift to $U$ lifts through $f$,
so equality puts its underlying point in this image. Conversely, if the
underlying point is in the image, `exists_lift_of_mem_range` applied to
$W\to U$ lifts the given geometric point into $W$ over its own algebraically
closed field. The criterion on $W$ then gives equality for the original
lift. This proves the required equivalence for every geometric lift.
