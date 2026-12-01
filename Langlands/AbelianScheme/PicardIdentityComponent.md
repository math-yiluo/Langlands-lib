# The identity component of the Picard scheme over a field

The module `Langlands/AbelianScheme/PicardIdentityComponent.lean` defines the
predicate `Langlands.AbelianScheme.IsPicardIdentityComponent`, which says that
a given commutative group scheme over a field is the identity component
`Pic⁰_{X/k}` of the Picard scheme of a `k`-scheme `X`.

## Definition

Let `k` be a field, `p : X ⟶ Spec k` a morphism of schemes and
`P : CommGroupScheme (Spec k)` a commutative group scheme over `k`.
`IsPicardIdentityComponent p P` holds when there are

- a commutative group scheme `Q : CommGroupScheme (Spec k)`;
- a representation `e : (picardFunctor p).obj.RepresentableBy Q.X` of the
  relative Picard functor of `p` by the underlying `k`-scheme of `Q`. Here
  `AlgebraicGeometry.picardFunctor p` (from the WeilConjectures package,
  `WeilConjectures/AlgebraicGeometry/Picard/Defs.lean`) is the fppf
  sheafification on schemes over `k` of the presheaf `T ↦ Pic (X ×_k T)`;
- a homomorphism `i : P ⟶ Q` of commutative group schemes,

such that

- `AlgebraicGeometry.IsPicardMul p e`
  (`WeilConjectures/AlgebraicGeometry/Picard/Group.lean`): for every
  `k`-scheme `T`, sending the class of a line bundle on `X ×_k T` to the
  point of `Q` classifying it is a group homomorphism `Pic (X ×_k T) → Q(T)`,
  so the group law of `Q` is the tensor product of line bundles;
- `Langlands.GroupScheme.IsRelativeIdentityComponent Q.toGrp
  (CommGroupScheme.groupHom i)`
  (`Langlands/GroupScheme/RelativeIdentityComponent.lean`): `i` is an open
  immersion, and a `T`-point of `Q` factors through `i` exactly when its
  image in the fibre of `Q` over the point of `Spec k` lies in the connected
  component of the identity.

So `Q` is the Picard scheme `Pic_{X/k}` with its group structure given by the
tensor product, and `i` identifies `P` with the identity component
`Pic⁰_{X/k}` as an open subgroup. The predicate asserts the existence of `Q`,
so it can hold only when the Picard functor of `p` is representable by a
scheme. The group law of `Q` is determined by `IsPicardMul`, since every
element of `Pic_{X/k}(T)` is, fppf-locally on `T`, the class of a line
bundle; as `i` is a homomorphism and an open immersion, the group law of `P`
is the restriction of that of `Q`.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`):

- §8.2, Theorem 3 (Murre and Oort; printed p. 211, PDF p. 218): for a proper
  scheme `X` over a field `k`, `Pic_{X/k}` is representable by a scheme
  locally of finite type over `k`. Thus `Q` exists for every proper `p`.
- §8.4, after Theorem 3 (printed p. 233, PDF p. 240): over a field, `Pic_{X/k}`
  is a group scheme and `Pic⁰_{X/k}` denotes its identity component; for a
  general base `S`, `Pic⁰_{X/S}` is the subfunctor of `Pic_{X/S}` of the
  elements whose restrictions to all fibres belong to `Pic⁰`. The definition
  above is the case of a field. A connected group scheme locally of finite
  type over a field is of finite type (same page), so `Pic⁰_{X/k}` is of
  finite type when `X` is proper.

The predicate is used for curves in §9.2, Example 8, and §9.4, Theorem 1, of
the same book; see `SemistablePicardZeroModelStatement`,
`CurvePicardZeroAlbaneseStatement` and
`SemistablePicardZeroSemiabelianStatement` in `Langlands/AbelianScheme`.
