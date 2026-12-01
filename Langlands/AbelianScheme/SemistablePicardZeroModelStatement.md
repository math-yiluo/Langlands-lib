# `Pic⁰` of a semistable curve over a discrete valuation ring

`Langlands.AbelianScheme.SemistablePicardZeroModelStatement` says that the
identity component `Pic⁰_{X/V}` of the Picard functor of a semistable curve
`X` over a discrete valuation ring `V` is a smooth, separated, quasi-compact
commutative group scheme over `V`, in the form: there is such a group scheme
whose fibre over every field-valued point of `Spec V` is the identity
component of the Picard scheme of the corresponding fibre of `X`. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. For

- a discrete valuation ring `V` (`CommRing V`, `IsDomain V`,
  `IsDiscreteValuationRing V`);
- a scheme `X` with `x : X ⟶ Spec V` such that `IsSemistableCurve x`
  (`Langlands/AbelianScheme/SemistableCurve.lean`: `x` is proper and flat,
  and its fibre over the algebraic closure of the residue field of each
  point of `Spec V` is reduced, connected, one-dimensional, with only smooth
  points and ordinary double points),

there is a commutative group scheme `G : CommGroupScheme (Spec V)` such that

- the structure morphism `G.X.hom` is smooth, separated and quasi-compact;
- for every field `k`, every morphism `t : Spec k ⟶ Spec V`, and every
  scheme `Y` with `y : Y ⟶ Spec k` and `j : Y ⟶ X` such that
  `IsPullback j y x t` (so `Y` is the fibre `X ×_V Spec k`),
  `IsPicardIdentityComponent y ((CommGroupScheme.baseChange t).obj G)`
  (`Langlands/AbelianScheme/PicardIdentityComponent.lean`): the base change
  of `G` along `t` is the identity component of the Picard scheme of `y`,
  with the group law given by the tensor product of line bundles.

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`).

- §9.2, Definition 6 (printed pp. 245–246, PDF pp. 252–253): semi-stable
  curves over a scheme. `IsSemistableCurve` gives the conditions of this
  definition other than the genus condition (ii); that condition holds for
  some `g` because `Spec V` is connected and, by flatness, the Euler
  characteristic `1 - dim H¹(X_s̄, 𝒪)` of the geometric fibres (which are
  reduced, connected and proper) is constant.
- §8.4, after Theorem 3 (printed p. 233, PDF p. 240): `Pic⁰_{X/S}` is the
  subfunctor of `Pic_{X/S}` of the elements whose restrictions to all fibres
  lie in the identity components `Pic⁰_{X_s/k(s)}`.
- §9.4, Theorem 1 (Deligne; printed p. 259, PDF p. 266): for a semi-stable
  curve `X → S` locally of finite presentation, `Pic_{X/S}` is a smooth
  algebraic space over `S`, and `Pic⁰_{X/S}` is a smooth separated
  `S`-scheme which is semi-abelian.

The proposition holds with `G = Pic⁰_{X/V}`:

- `x` is proper over the noetherian scheme `Spec V`, hence of finite
  presentation, so Theorem 1 of §9.4 applies: `G` is a smooth separated
  `V`-scheme, and a commutative group scheme under the tensor product of
  line bundles.
- The Picard functor commutes with base change, and `Pic⁰` is defined
  fibrewise; the identity component of a group scheme locally of finite type
  over a field is compatible with field extensions. Hence for
  `t : Spec k ⟶ Spec V` the base change of `G` along `t` represents the
  subfunctor `Pic⁰_{Y/k}` of `Pic_{Y/k}`. The Picard functor of the proper
  `k`-scheme `Y` is representable by a scheme (§8.2, Theorem 3, Murre and
  Oort; printed p. 211, PDF p. 218), whose identity component is the open
  subscheme representing `Pic⁰_{Y/k}`; this is
  `IsPicardIdentityComponent y`.
- `G` is quasi-compact over `Spec V`: its two fibres are identity components
  of Picard schemes over fields, which are connected and locally of finite
  type, hence of finite type (§8.4, printed p. 233, PDF p. 240). Every open
  cover of `G` therefore has a finite subfamily covering the generic fibre
  and a finite subfamily covering the special fibre, and together they cover
  `G`.

The proposition is stated over a discrete valuation ring, the case needed
for `SemistableJacobianSemiabelianModelStatement`; the fibrewise formulation
avoids the Picard functor over `V` itself, which is in general only an
algebraic space. The semi-abelian property of Theorem 1 is not part of this
proposition; for the geometric special fibre it is
`SemistablePicardZeroSemiabelianStatement` (§9.2, Example 8).
