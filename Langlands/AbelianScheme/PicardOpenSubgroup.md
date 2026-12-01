# Open subgroups of the relative Picard functor

The module `Langlands/AbelianScheme/PicardOpenSubgroup.lean` defines the
predicate `Langlands.AbelianScheme.IsPicardOpenSubgroup`, which says that a
group scheme `G` over `S`, through a given morphism `φ` from its functor of
points, is an open subgroup of the relative Picard functor `Pic_{X/S}` of a
morphism `f : X ⟶ S`.

## Definition

Let `f : X ⟶ S` be a morphism of schemes, `G : GroupScheme S` a group scheme
over `S` (`Langlands/AbelianScheme/GroupScheme.lean`: a group object in
`Over S`), and

`φ : (Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYoneda S).obj G.X ⟶ (picardFunctor f).obj`

a morphism of presheaves on schemes over `S` from the functor of points
`T ↦ ULift (T ⟶ G.X)` of `G` to the relative Picard functor. Here
`AlgebraicGeometry.picardFunctor f` (WeilConjectures package,
`WeilConjectures/AlgebraicGeometry/Picard/Defs.lean`) is the fppf
sheafification of the presheaf `T ↦ Pic (X ×_S T)`, valued in `Type (u + 1)`;
`schemeYoneda S` is `uliftYoneda`, which lifts the functor of points to the
same universe. `IsPicardOpenSubgroup f G φ` is the conjunction of:

- `Langlands.AlgebraicGeometry.AlgebraicSpace.IsOpenImmersion φ`
  (`Langlands/AlgebraicGeometry/AlgebraicSpace/SchemeLocalGeometry.lean`):
  `φ` is representable, and for every `S`-scheme `U` and every morphism from
  the functor of points of `U` to `Pic_{X/S}`, the base change of `φ` is
  represented by an open immersion of schemes into `U`;
- for every `S`-scheme `T` there is a group homomorphism
  `h : (T ⟶ G.X) →* (picardFunctorGrp f).obj (op T)` with `h a = φ(a)` for
  every `T`-point `a`. Here `(T ⟶ G.X)` carries the pointwise group law of
  the group object `G.X`, and `AlgebraicGeometry.picardFunctorGrp f`
  (`WeilConjectures/AlgebraicGeometry/Picard/Group.lean`) is `Pic_{X/S}` as
  a presheaf of groups, whose group law is induced by the tensor product of
  invertible modules; its underlying presheaf of sets is
  `(picardFunctor f).obj` by definition
  (`AlgebraicGeometry.picardFunctorGrp_comp_forget`). So on the points over
  every `T`, `φ` is a group homomorphism.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`).

- §8.4, after Theorem 3 (printed p. 233, PDF p. 240): for a general base `S`,
  `Pic⁰_{X/S}` is the subfunctor of `Pic_{X/S}` of the elements whose
  restrictions to all fibres lie in the identity components of the Picard
  schemes of the fibres; if `Pic_{X/S}` is an algebraic space (resp. a
  scheme) smooth along the unit section, then `Pic⁰_{X/S}` is represented by
  an open subspace (resp. an open subscheme) of `Pic_{X/S}`.
- §9.4, Theorem 1 (Deligne; printed p. 259, PDF p. 266): for a semi-stable
  curve `X → S`, `Pic⁰_{X/S}` is represented by an open subspace of
  `Pic_{X/S}` which is a smooth separated `S`-scheme.

`IsPicardOpenSubgroup` expresses "the subgroup functor `Pic⁰_{X/S}` is an
open subspace of `Pic_{X/S}` represented by the scheme `G`" without requiring
`Pic_{X/S}` itself to be an algebraic space: the open immersion is a
relatively representable morphism of presheaves, and `φ` is the inclusion of
the subfunctor. Since `φ` is an open immersion, it is a monomorphism, so `G`
is isomorphic to the subfunctor given by the image of `φ`, and that subfunctor
is a subgroup of `Pic_{X/S}`.

The predicate does not say which open subgroup `G` is; for instance it holds
for `Pic⁰_{X/S}` and also for any open subgroup scheme containing it. A
fibrewise connectedness condition on `G`, as in
`Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupStatement`, singles
out the identity component.
