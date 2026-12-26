# Smooth charts for bundles under a power of the restriction of units

`Langlands.Ngo.Hitchin.UnitPowerBunAtlasStatement.{u, v}` is a proposition. This module
states it and does not prove it.

## The statement

Let `k : Type u` be a field and `X : Over (Spec (.of k))` with `IsProper X.hom`. Let
`p : Z ⟶ X.left` be finite, flat and locally of finite presentation. Let `J` and `K` be
commutative group schemes over `X.left`, with `J` affine and smooth over `X.left`. Let `I : Type v` be a
finite type. Given

* `UnitRestriction p J`: for every test scheme `T` over `X.left`, the points
  `T ⟶ J.X` are naturally the units of the global functions on `T ×_X Z`, so `J` is the
  Weil restriction of the multiplicative group along `p`;
* `PowerCoordinates J K I`: homomorphisms `proj i : K ⟶ J` and `single i : J ⟶ K`
  presenting `K` as the power `J ^ I`,

the conclusion is
`Langlands.AlgebraicGeometry.Stacks.HasLocallyFiniteTypeSmoothSchemeAtlas (bunStack X K.toGrp)`.
Unfolded, there are a scheme `U` over `Spec k`, locally of finite type, and a family of
`K`-torsors on `U ×_k X` such that for every scheme `T` over `Spec k` and every family of
`K`-torsors on `T ×_k X` the point fibre (pairs of a map to `U` and an isomorphism of the
pulled back torsors, `Stacks.pointFiberPresheaf`) is represented by a scheme smooth and
surjective over `T`.

## Mathematical justification

The units of `T ×_X Z` are the points of `J`, so `J`-torsors on `X_T` correspond to
line bundles on `Z_T = T ×_k Z`. This is the comparison of torsors under the Weil
restriction of the multiplicative group with multiplicative torsors on the cover, stated
over the base itself by `UnitTorsorStatement` (module `Langlands.Ngo.Hitchin.UnitTorsors`,
proved as `unitTorsorStatement`); the families needed here are its version over `X_T`.
Since `p` is finite and `X` is proper over `k`, `Z` is proper over `k`, and the Picard stack
of a proper scheme over a field has a smooth surjective scheme atlas locally of finite
type (`Langlands.AlgebraicGeometry.Picard.FieldPicardStackAtlasStatement`, proved as
`fieldPicardStackAtlas`, following the Stacks Project on the algebraicity of the Picard
stack). The line bundles of that atlas are a family of a different groupoid, so they must
be transported to `J`-torsors on `U ×_k X`. A `K`-torsor is the same as an `I`-tuple of
`J`-torsors through the power coordinates, so a product of `I` copies of a Picard atlas of
`Z` over `k`, with the product family, is an atlas for `K`-bundles. A finite product of
schemes locally of finite type over `k` is again locally of finite type, and products of
smooth surjective maps are smooth and surjective.

## Use

This is a derived step towards `InducedReductionAtlasArbitraryOrderStatement` (module
`Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrder`). There the group `K` is the
power of the restriction of units along a cover of curves, and `W` is a power of `K`. The
statement supplies charts of the source stacks for the norm and the differences.
For the comparison of an induced torus with the Picard stack of the normalized
cover, see the proof of Lemma 6.6 in Ngô, *Fibration de Hitchin et endoscopie*
(arXiv:math/0406599v4, p. 32). Its Corollary 6.7 enters the calculation of the
dual component groups of regular centralizer Picard stacks in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3, pp. 72–73.
The hypotheses
`IsAffineHom J.X.hom` and `Smooth J.X.hom` hold for the restriction of units along a
finite locally free morphism. They are included because the torsor comparison
`UnitTorsorStatement` is stated with them.
