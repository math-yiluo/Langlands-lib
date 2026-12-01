# The Albanese variety of a curve is `Pic⁰`

`Langlands.AbelianScheme.CurvePicardZeroAlbaneseStatement` says that for a
smooth proper geometrically connected curve over a field, the abelian
variety of an Albanese pair is isomorphic, as a commutative group scheme, to
the identity component of the Picard scheme of the curve. The module states
the proposition and does not prove it.

## Statement

The universe is `u`. For

- a field `k`;
- a scheme `C` with `c : C ⟶ Spec k` such that `IsSmoothProperCurve c`
  (`Langlands/AbelianScheme/CurveAlbanese.lean`: smooth of relative
  dimension one, proper and geometrically connected);
- an abelian scheme `J` over `Spec k` with `F : C ×_k C ⟶ J` such that
  `IsAlbanese c J F` (same file: `F` lies over `k` through the first
  projection, vanishes on the diagonal, and every such morphism to an
  abelian scheme factors uniquely through a homomorphism from `J`);
- a commutative group scheme `P` over `Spec k` with
  `IsPicardIdentityComponent c P`
  (`Langlands/AbelianScheme/PicardIdentityComponent.lean`),

the commutative group schemes `J.toCommGroupScheme` and `P` are isomorphic.

## Relation to the sources

J. S. Milne, *Jacobian varieties*, registered as
`milne-jacobian-varieties-1986-author-2021`, Proposition 6.4 and Remark 6.5
(PDF pp. 20–21): for a complete nonsingular curve `C` of positive genus, the
Jacobian `J = Pic⁰_{C/k}` with the map `(P₁, P₂) ↦ [P₁] - [P₂]` from
`C × C` has the universal property `IsAlbanese` describes. Since an Albanese
pair is unique up to a unique isomorphism compatible with the maps from
`C ×_k C`, `J` is isomorphic to `Pic⁰_{C/k}` by an isomorphism that sends
the identity to the identity; a morphism of abelian varieties preserving the
identity is a homomorphism (J. S. Milne, *Abelian varieties*, registered as
`milne-abelian-varieties-1986-author-2022`, Corollary 2.2, PDF p. 3), so the
isomorphism is one of group schemes. For a curve of genus zero, `J` and
`Pic⁰_{C/k}` are both zero: morphisms from `C ×_k C` to abelian varieties are
constant on the geometrically rational variety `C ×_k C`, and the Picard
scheme of a geometrically rational curve has discrete fibres
(`Pic⁰_{C/k}` has tangent space `H¹(C, 𝒪_C) = 0`).

Here `Pic⁰_{C/k}` is the identity component of the Picard scheme of `c`
with the group law given by the tensor product of line bundles, as in
`IsPicardIdentityComponent`; the Picard scheme exists by Bosch, Lütkebohmert
and Raynaud, *Néron Models*, §8.2, Theorem 3 (printed p. 211, PDF p. 218).
