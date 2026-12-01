# `Pic⁰` of a semistable curve over a DVR as an open subgroup of `Pic`

`Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupStatement` is
Deligne's theorem on the identity component of the Picard functor of a
semistable curve, over a discrete valuation ring: `Pic⁰_{X/V}` is an open
subgroup of the relative Picard functor `Pic_{X/V}`, represented by a smooth,
separated, quasi-compact commutative group scheme over `V` with geometrically
connected fibres. The module states the proposition and does not prove it.

## Statement

The universe is `u`. For

- a discrete valuation ring `V` (`CommRing V`, `IsDomain V`,
  `IsDiscreteValuationRing V`);
- a scheme `X` with `x : X ⟶ Spec V` such that `IsSemistableCurve x`
  (`Langlands/AbelianScheme/SemistableCurve.lean`: `x` is proper and flat,
  and its fibre over the algebraic closure of the residue field of each
  point of `Spec V` is reduced, connected, one-dimensional, with only smooth
  points and ordinary double points),

there are a commutative group scheme `G : CommGroupScheme (Spec V)` and a
morphism

`φ : (Langlands.AlgebraicGeometry.AlgebraicSpace.schemeYoneda (Spec V)).obj G.X ⟶ (picardFunctor x).obj`

from the functor of points of `G` to the relative Picard functor of `x`
(`AlgebraicGeometry.picardFunctor x`, the fppf sheafification of
`T ↦ Pic (X ×_V T)`, from `WeilConjectures/AlgebraicGeometry/Picard/Defs.lean`)
such that

- the structure morphism `G.X.hom` is smooth, separated, quasi-compact and
  geometrically connected (`AlgebraicGeometry.GeometricallyConnected`: its
  fibre over every field-valued point of `Spec V` is connected);
- `IsPicardOpenSubgroup x G.toGrp φ`
  (`Langlands/AbelianScheme/PicardOpenSubgroup.lean`): `φ` is an open
  immersion of presheaves (every base change of `φ` along a morphism from a
  scheme is represented by an open immersion of schemes), and on the points
  over every `V`-scheme `T`, `φ` is a group homomorphism from the group law
  of `G` to the group law of `Pic_{X/V}` given by the tensor product of
  invertible modules.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`).

- §9.4, Theorem 1 (Deligne; printed p. 259, PDF p. 266): for a semi-stable
  curve `X → S` locally of finite presentation, `Pic_{X/S}` is a smooth
  algebraic space over `S`, and the identity component `Pic⁰_{X/S}` is a
  smooth separated `S`-scheme. The introduction of §9.4 (same page) adds
  that, `Pic_{X/S}` being smooth, `Pic⁰_{X/S}` is represented by an open
  subspace of `Pic_{X/S}`.
- §8.4, after Theorem 3 (printed p. 233, PDF p. 240): `Pic⁰_{X/S}` is the
  subfunctor of `Pic_{X/S}` of the elements whose restrictions to all fibres
  lie in the identity components `Pic⁰_{X_s/k(s)}`; over a field, a connected
  group scheme locally of finite type is of finite type.
- §9.2, Definition 6 (printed pp. 245–246, PDF pp. 252–253): semi-stable
  curves. `IsSemistableCurve` gives the conditions of this definition other
  than the genus condition; over the connected base `Spec V` that condition
  holds for some genus because, by flatness, the Euler characteristic of the
  geometric fibres is constant.

The proposition holds with `G = Pic⁰_{X/V}` and `φ` its inclusion into
`Pic_{X/V}`:

- `x` is proper over the noetherian scheme `Spec V`, hence of finite
  presentation, so Theorem 1 of §9.4 applies: `G` is a smooth separated
  `V`-scheme representing an open subspace of `Pic_{X/V}`. It is a subgroup
  functor, so its group law, induced from `Pic_{X/V}`, is the tensor product
  of invertible modules, and it is commutative.
- The fibres of `G` are the identity components of the Picard schemes of the
  fibres of `x`, by the fibrewise definition of `Pic⁰`. The identity component
  of a group scheme locally of finite type over a field is geometrically
  connected and compatible with field extensions, so `G.X.hom` is
  geometrically connected.
- `G` is quasi-compact over `Spec V`: its two fibres are connected and
  locally of finite type over fields, hence of finite type (§8.4). Every open
  cover of `G` has a finite subfamily covering the special fibre; the
  complement of its union is closed in `G` and contained in the generic
  fibre, which is quasi-compact, so finitely many further members cover it.

The connectedness of the fibres characterises `Pic⁰_{X/V}` among the open
subgroups of `Pic_{X/V}` represented by smooth schemes: the fibres of such a
subgroup are open subgroups of the Picard schemes of the fibres, and a
connected one is the identity component.

Together with representability of the Picard functor of a proper scheme
over a field (BLR §8.2, Theorem 3, printed p. 211), this proposition implies
`Langlands.AbelianScheme.SemistablePicardZeroModelStatement`:
for `t : Spec k ⟶ Spec V` with `k` a field, the base change of `φ` along `t`
is an open subgroup of the Picard functor of the fibre `X ×_V Spec k`, which
is represented by a group scheme `Q`; the base change of `G` is then an open,
smooth and connected subgroup scheme of `Q`, hence its identity component.
The semi-abelian property of Theorem 1 is not part of this proposition.
