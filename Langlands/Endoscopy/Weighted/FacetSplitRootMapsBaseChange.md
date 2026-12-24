# Scalar extension of Kostant root maps

The module `Langlands.Endoscopy.Weighted.FacetSplitRootMapsBaseChange` extends a
family of Kostant root maps of a split pinning `p` of an affine group scheme `G`
over a field `k` along an algebraic field extension `F / k`. The result is a
family of Kostant root maps of the extended pinning `p.baseChange (F := F)`,
with the same coefficients. The module also shows that the simple lifts of the
extended family are the scalar extensions of the original simple lifts.

Notation: `G_F` is the base change of `G` along `algebraBaseMap k F`, and `bc`
is that base map. The module declares local instances. They say that `G_F` and
the base change of the standard line are affine, that the standard line over
any field is affine, and that the standard line over `k` is locally of finite
type. The last holds because the standard line is a smooth vector group.

## One-parameter maps (namespace `RootMapBaseChange`)

- `eq_scalarPoint_crd A`. A point of the standard line is the scalar point of
  its coordinate (`VectorGroup.points_ext`).
- `extend u`. For `u` from the standard line over `k` to `G`, this is the map
  from the standard line over `F` to `G_F`: the inverse of
  `VectorGroup.fieldBaseChangeIso k F 1` followed by the base change of `u`.
- `extend_point` and `extend_comp`. Under the comparison of points
  `baseChangePointsEquiv bc G T`, evaluating `extend u` at a point of the
  standard line is evaluating `u` at the scalar point with the same coordinate,
  over the restricted test scheme.
- `extend_isTorusEquivariant`. If `u` is torus equivariant for a character `α`
  of a torus `T₀` of `G`, then `extend u` is equivariant for the extended torus
  and the extended character `characterLattice.baseChange bc T₀ α`.
- `extend_cocharacter`. A cocharacter point of the extended torus corresponds
  to the cocharacter point of `T₀` under the comparison of points.
- `crd_scalarPoint`. The coordinate of a scalar point over the restricted test
  scheme is the scalar.
- `extend_relation`. The rank-one relation `RootCell.RelationOver` of a pair of
  maps and a cocharacter persists under extension. The proof applies the
  relation over `k` on the restricted test scheme to the scalar points of the
  coordinates. It then transports the result with the injective comparison of
  points, using `extend_comp` and `extend_cocharacter`.
- `extend_derivative`. The differential of `extend u` at the standard tangent
  vector is the scalar extension `Lie.schemeScalarExtension` of the differential
  of `u`. The proof goes through
  `VectorGroup.targetMapLinear_fieldBaseChangeIso_standardEpsilon` and
  `Lie.targetMapLinear_schemeScalarExtension_one_tmul`.
- `crd_affinePoint` and `affineBaseChangeEquiv_simpleRootPoint`. For `t : k`,
  the comparison `Lie.affineBaseChangeEquiv k F G F` sends the simple root point
  of `extend u` at `algebraMap k F t` to the scalar extension
  `Lie.affineMap G (Algebra.ofId k F)` of the simple root point of `u` at `t`.
  The proof compares the coordinates of the two points of the standard line
  (`RootCell.crd_comp`) and uses `Scheme.ΓSpecIso_inv_naturality`.

## Kostant root maps (namespace `KostantRootMaps`)

- `fieldBaseChange r` (for `[Algebra.IsAlgebraic k F]`). The positive and
  negative maps at a simple root `a` of the extended pinning are the extensions
  of those of `r` at the simple root `(p.baseChangeSimpleEquiv).symm a`. The
  coefficient at `a` is the coefficient of `r` at that simple root. The weight
  conditions come from `extend_isTorusEquivariant` (with `map_neg` for the
  negative map) and the relation from `extend_relation`. For the tangent
  condition, write `a` as the image of a simple root `a₀` over `k`. The extended
  root vector at `a` is the scalar extension of the root vector at `a₀`
  (`SplitPinning.baseChange_rootVector`). The condition then follows from the
  tangent condition of `r` at `a₀` and `extend_derivative`, with the integer
  coefficient moved through the scalar extension.
- `affineBaseChangeEquiv_simpleLift r a`. The comparison
  `Lie.affineBaseChangeEquiv k F G F` sends the simple lift of
  `r.fieldBaseChange` at `p.baseChangeSimpleEquiv a` to
  `Lie.affineMap G (Algebra.ofId k F) (r.simpleLift a)`. Both sides are
  products of three simple root points with scalars `1`, `-1`, `1`. Both maps are
  multiplicative, so the identity follows factor by factor from
  `affineBaseChangeEquiv_simpleRootPoint`.
