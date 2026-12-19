# Statement: Jordan components of a rational point in characteristic zero

`Langlands.GroupScheme.JordanComponentsStatement.{u} : Prop` is a statement-only,
`Prop`-valued definition. This module does not prove it, and it adds no other definitions,
theorems or axioms. It imports:

- [`IdentityComponent`](IdentityComponent.md), which provides `identityComponent` and its
  inclusion `identityComponentι`;
- [`Reductive.Basic`](Reductive/Basic.md), which provides `IsConnectedReductive` and
  `IsClosedSubgroup`;
- [`Rational.Characters`](Rational/Characters.md), which provides the group
  `rationalPoints G` of rational points and the homomorphism `rationalPoints.map`, and
  through its imports the structure `CommGroupScheme` and the predicate `IsTorus`.

`GroupScheme S` is `Grp (Over S)`. `rationalPoints G` is the group of morphisms
`Over.mk (𝟙 (Spec K)) ⟶ G.X` with the group structure of `G`, and `rationalPoints.map f`
is postcomposition with `f`.

## Statement and quantifiers

The proposition quantifies over:

- an algebraically closed field `K : Type u` of characteristic zero;
- a group scheme `G` over `Spec K` with a proof `hG : IsConnectedReductive G`;
- a rational point `g : rationalPoints G`.

It asserts that there are rational points `s u : rationalPoints G` such that:

1. `s * u = g` and `s * u = u * s`;
2. there are a commutative group scheme `T` over `Spec K` with `IsTorus T.toGrp` and a
   homomorphism `i : T.toGrp ⟶ G` such that `s` lies in the range of
   `rationalPoints.map i`;
3. for every group scheme `H` over `Spec K` and homomorphism `j : H ⟶ G` with
   `hj : IsClosedSubgroup j` (the underlying morphism of schemes is a closed immersion)
   and `hH : Smooth H.X.hom`, if `g` lies in the range of `rationalPoints.map j`, then `s`
   lies in that range and `u` lies in the range of
   `rationalPoints.map (identityComponentι H ≫ j)`.

The identity component `identityComponent H` needs `Smooth H.X.hom` and
`IsAffineHom H.X.hom` as instances. The first is the hypothesis `hH`. The second is derived
inside the statement, as in `FiniteOrderFixedComponentStatement`: `j` is a closed immersion
and `G` is affine over `K` by `hG.isAffineHom`.

Since `rationalPoints.map j` is injective when `j` is a closed immersion, item 3 says that
`s` and `u` belong to every smooth closed subgroup `H` containing `g`, and that `u` belongs
to its identity component `H⁰`.

## Mathematical origin

The points `s` and `u` are the semisimple and unipotent parts `g = g_s g_u` of the
multiplicative Jordan decomposition. The sources are from J. S. Milne, *Algebraic Groups:
The Theory of Group Schemes of Finite Type over a Field*, Cambridge University Press, 2017
(corrected reprint, 2022), whose numbering is used below.

- **Existence.** Theorem 9.18: over a perfect field every `g ∈ G(K)` has unique commuting
  `g_s, g_u ∈ G(K)` with `g = g_s g_u` such that `r(g_s)` is semisimple and `r(g_u)` is
  unipotent in every representation `r` of `G`. This gives item 1.
- **Torus.** Corollary 17.36: in a connected group variety over an algebraically closed
  field, every semisimple element lies in a maximal torus. The inclusion of that torus is
  the homomorphism `i` of item 2.
- **Closed subgroups.** Paragraph 9.21: homomorphisms of algebraic groups preserve Jordan
  decompositions. Applied to the closed immersion `j`, the Jordan components of a preimage
  `h ∈ H(K)` of `g` map to `g_s` and `g_u`, so both lie in `H(K)`.
- **Identity component.** Paragraph 14.30: in characteristic zero a unipotent element `u`
  of an algebraic group `H` is `φ(1)` for a homomorphism `φ : 𝔾_a ⟶ H`. Since `𝔾_a` is
  connected, `φ` factors through `H⁰`, so `u ∈ H⁰(K)`.

This last step uses characteristic zero: in characteristic `p > 0` a unipotent element can
represent a non-trivial element of the component group (for instance in a finite group of
order `p` viewed as a constant group scheme).

## Intended use

Together with `FiniteOrderStableTorusStatement` in
[`FiniteOrderStableTorusStatement`](FiniteOrderStableTorusStatement.md), the statement
implies `FiniteOrderFixedComponentStatement` in
[`FiniteOrderFixedComponentStatement`](FiniteOrderFixedComponentStatement.md). Take `H` to
be the closed representative of the fixed subgroup of an automorphism of finite order: the
unipotent part of a fixed point lies in the identity component of the fixed-point group,
and the semisimple part is fixed and lies in a torus.

## Scope

All objects are in universe `u`. The proposition does not state:

- the uniqueness of the decomposition;
- that `s` is semisimple or `u` unipotent in the sense of representations, beyond the
  consequences recorded in items 2 and 3;
- anything over fields that are not algebraically closed or have positive characteristic.
