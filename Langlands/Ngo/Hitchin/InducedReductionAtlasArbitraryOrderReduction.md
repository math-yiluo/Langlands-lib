# Lifted charts for the norm and differences from bundle charts and geometric lifting

`Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrderReductionStatement.{u, v, w, e}`
is the proposition

```lean
UnitPowerBunAtlasStatement.{u, w} → UnitPowerBunAtlasStatement.{u, max w v} →
  ExtensionPresentationStatement.{u} → InducedNeutralLiftsStatement.{u, v, w, e} →
    InducedReductionAtlasArbitraryOrderStatement.{u, v, w, e}
```

in module `Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrderReduction`. This module
only defines the proposition. It proves none of the four named propositions. It says only
that the conclusion follows from the other three, the first used at two universes.

## The four propositions

All are Prop-valued definitions in the namespace `Langlands.Ngo.Hitchin`, used unchanged.

- `UnitPowerBunAtlasStatement` (module `Langlands.Ngo.Hitchin.UnitPowerBunAtlas`), used at
  two universes of the index type. For a proper scheme `X` over a field, a finite flat
  finitely presented `p : Z ⟶ X.left`, a smooth affine commutative group `J`
  representing the units on the cover and
  a finite power `K` of `J`, the stack `bunStack X K.toGrp` has a smooth surjective scheme
  atlas locally of finite type. The index universe `w` serves the power `K = J ^ I`, and the
  universe `max w v` serves `W = K ^ G = J ^ (I × G)`.
- `ExtensionPresentationStatement` (module `Langlands.Ngo.Hitchin.ExtensionPresentation`).
  Over a proper smooth curve, take a smooth surjective homomorphism of smooth affine
  commutative groups with geometric lifting of torsors. Extending a smooth surjective
  presentation of the source stack along it gives a presentation of the target stack.
- `InducedNeutralLiftsStatement` (module `Langlands.Ngo.Hitchin.InducedNeutralLifts`). The
  hypotheses are those of the conclusion. On the base change of the curve to an
  algebraically closed field, every torsor under the neutral fixed group lifts through
  the norm `A.norm`, and every torsor under the neutral norm kernel lifts through the
  differences `A.diff`.
- `InducedReductionAtlasArbitraryOrderStatement` (module
  `Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrder`), the conclusion. For a cover
  of smooth curves with a simply transitive action over a nonempty étale locus, both neutral
  norm presentations for the induced action on a power of the restriction of units admit
  a `ReductionAtlas`.

## How the conclusion follows

A `ReductionAtlas X i` for `i : J ⟶ K` consists of a chart of the classes of `K`-torsors,
locally of finite type, a family of `J`-torsors and a family of `K`-torsors on it, an
equivariant map between them, and the identification of the chart's object with the
class of the `K`-family. Such a structure comes from any family of `K`-torsors over a
scheme `U` locally of finite type that is a smooth surjective presentation of the
`K`-stack, together with a `J`-family mapping to it, through
`familyAtlasOfPresentation` (module `Langlands.Ngo.Hitchin.StackFamilyAtlas`).

For the norm, the first proposition gives a presentation of the stack of `K`-torsors over
some `U`. Extending its family along `A.norm`, which is possible since both groups are
affine (`FppfTorsor.Along.exists_extension`), gives a family of `A.fixed.group`-torsors. The
second and third propositions say that it is a presentation. For the differences, the
same applies to `W`. Its coordinates as `J ^ (I × G)` come from composing the two power
coordinates. The affineness of the two neutral groups follows from the Library results
`regularNormFibres` and `PowerCoordinates.NeutralNorm.neutral_fixed`,
`neutral_kernel` with `NeutralInclusion.affine`. These are the connected fibres over the
regular open and the affineness of neutral components over a curve.

This decomposition comes from the data required by `ReductionAtlas`. The two
geometric lifting assertions concern these particular maps, while the source
presentations and the transfer of presentations are general statements about
stacks of torsors. The implication leaves the proofs of all three inputs open.
