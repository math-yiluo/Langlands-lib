# Push-out of the cover of a split torus by K₂ along a Steinberg symbol

The module `Langlands.Covering.BrylinskiDeligne.TorusK2CoverPushout` relates
three central extensions of the points of a split torus: the cover by K₂, its
push-out along the homomorphism attached to a Steinberg symbol, and the cover
whose cocycle is written with that symbol. All declarations are in the
namespace `Langlands.Covering.BrylinskiDeligne.TorusK2Cover`.

## Setting

- `F : Type u` is a field, with no hypothesis on its size or characteristic;
  it is not assumed to be a local field and carries no topology.
- `T` is a `CommGroupScheme` over `Spec F` with `hT : IsSplitTorus T.toGrp`,
  `Y = cocharacterLattice T`, and `T(F) = rationalPoints T.toGrp`.
- `Q` is a quadratic form on `Y` and `D : Bisector Q`, so `D.form` is a
  bilinear form with `D(y, y) = Q(y)`.
- `A : Type v` is a commutative group and `s : SteinbergSymbol F A` is an
  arbitrary Steinberg symbol (bimultiplicative, with `s(a, b) = 1` when
  `a + b = 1`); `MilnorK2.lift s : MilnorK2 F →* A` is the homomorphism with
  `{a, b} ↦ s(a, b)` (module `Langlands.KTheory.MilnorK2`).

The field and the coefficient group live in independent universes `u` and
`v`.

The three extensions of `T(F)` are

1. `groupExtension hT D`, with middle group `Extension hT D` and kernel
   `MilnorK2 F`: the cover by K₂ of the module
   `Langlands.Covering.BrylinskiDeligne.TorusK2Cover`, whose cocycle on
   evaluated cocharacters is `{a, b}^{D(y, z)}`;
2. its push-out along `MilnorK2.lift s`: the group
   `Pushout hT D s = CentralPushout (groupExtension hT D) (central hT D) (liftCenter s)`
   of the module `Langlands.GroupTheory.ExtensionCentralPushout`, the quotient
   of `A × Extension hT D` by the central subgroup of pairs
   `((lift s k)⁻¹, inl k)` for `k ∈ MilnorK2 F`, where
   `inl = (groupExtension hT D).inl`;
3. `TorusSymbol.Extension hT D.form s.toPairing`, the tensor-symbol extension
   of the module `Langlands.GroupScheme.Torus.TensorSymbol` with kernel `A`,
   whose cocycle on evaluated cocharacters is `s(a, b)^{D(y, z)}`.

They are three different groups. The module supplies the maps between them.

## The symbol under the lift

`lift_symbol_toPairing`: for every bilinear form `B` on `Y` and all points
`x`, `z`,

```
MilnorK2.lift s (TorusSymbol.symbol hT B (MilnorK2.symbol F).toPairing x z)
  = TorusSymbol.symbol hT B s.toPairing x z.
```

Both sides are multiplicative in `x` and in `z`. A homomorphism out of `T(F)`
is determined by its values on the evaluated cocharacters `y(a)`, because
`TorusSymbol.unitsTensorPointEquiv` identifies `T(F)` with `Fˣ ⊗ Y` (the
private lemma `pointHom_ext`, by tensor induction). On a pair `y(a)`, `z(b)`
the two sides are `MilnorK2.lift s ({a, b}^{B(y, z)})` and `s(a, b)^{B(y, z)}`,
equal by `MilnorK2.lift_symbol`.

## The map of covers

`pushoutMap hT D s : Extension hT D →* TorusSymbol.Extension hT D.form s.toPairing`
sends `(k, x)` to `(MilnorK2.lift s k, x)`. It is the homomorphism
`NormalizedTwoCocycle.MapData.toMonoidHom` of the module
`Langlands.GroupTheory.CocycleMap` for the data `pushoutMapData`: the
coefficient map `MilnorK2.lift s`, the identity on points and the trivial
cochain; the compatibility of the two cocycles is `lift_symbol_toPairing`.

- `pushoutMap_left`, `pushoutMap_right`: the two coordinates.
- `pushoutMap_inl`: on the kernels it is `MilnorK2.lift s`.
- `projection_pushoutMap`: it lies over the identity of `T(F)`.
- `pushoutMap_sectionMap`: it carries the distinguished section `x ↦ (1, x)`
  to the distinguished section.
- `pushoutMap_surjective`: it is surjective when `MilnorK2.lift s` is.
- `ker_pushoutMap`: its kernel is the image of `(MilnorK2.lift s).ker` under
  the inclusion of `MilnorK2 F`.

## The push-out

`liftCenter s` is `MilnorK2.lift s` with values in `Subgroup.center A`, which
is all of `A`; the push-out construction takes its coefficient map in this
form. `pushoutLift hT D s` is the homomorphism out of the push-out given by
`centralPushoutLift` from the inclusion of `A` and `pushoutMap`: the class of
`(a, e)` goes to `a · pushoutMap e` (`pushoutLift_quotient`). The two maps
commute because `A` is central, and agree on `MilnorK2 F` by `pushoutMap_inl`.

`pushoutLift_bijective`. Injectivity: if `a · pushoutMap e = 1`, projecting to
`T(F)` shows that `e = inl k` for some `k ∈ MilnorK2 F`; then
`a · lift s k = 1` by `pushoutMap_inl` and the injectivity of the inclusion
of `A`, so `(a, e) = ((lift s k)⁻¹, inl k)` lies in the relation defining the
push-out. Surjectivity: `(a, x)` is the image of the class of `(a, (1, x))`,
by `pushoutMap_sectionMap` and `(a, x) = (a, 1) · (1, x)`.

`pushoutEquiv hT D s : Pushout hT D s ≃* TorusSymbol.Extension hT D.form s.toPairing`
is the resulting isomorphism. It is an isomorphism of extensions of `T(F)` by
`A`:

- `pushoutEquiv_inl`: it is the identity on the kernels `A`;
- `pushoutEquiv_fromOld`: composed with the map from the cover by K₂ into the
  push-out it is `pushoutMap`;
- `projection_pushoutEquiv`: it commutes with the projections to `T(F)`.

## Use and scope

For a local field `F` containing the `n`-th roots of unity and `s` the `n`-th
Hilbert symbol `(a, b)ₙ`, with values in `A = μₙ(F)`, extension 3 is the
`n`-fold cover of `T(F)` with cocycle `(a, b)ₙ^{D(y, z)}`, and `pushoutEquiv`
says that, as an abstract group, it is the push-out of the cover by K₂(F)
along the Hilbert symbol, compatibly with `μₙ(F)`, with the cover by K₂(F) and
with the projections to `T(F)`. The module itself is algebraic: it makes no
hypothesis on the field, contains no local field, no topology and no
particular symbol, and the statements hold for every Steinberg symbol. It
treats tori only; push-outs of covers of other reductive groups are not
considered here.

## Sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*,
Publ. Math. IHÉS 94 (2001): 10.1 and Construction 10.3, printed pp. 69–70, obtain
the topological central extension of `G(F)` for a local field `F` by pushing
the extension by K₂(F) out along `K₂(F) → K₂^cont(F)`; formula (3.9.3), printed
p. 31, is the cocycle of a split torus. Source
`brylinski-deligne-2001-central-extensions`.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018): §2.6, printed p. 201, realizes the cover
of the torus by K₂ as `T × K₂` with the group law given by the bisector,
`(t₁, 1) · (t₂, 1) = (t₁t₂, ∏ᵢ {xᵢ₁(t₁), xᵢ₂(t₂)})` for `D = Σᵢ xᵢ₁ ⊗ xᵢ₂`;
§3.1, printed p. 204, defines the covering group
by pushing the extension by K₂(F) out along the `n`-th Hilbert symbol
`K₂(F) → μₙ(F)`; §3.3, printed p. 205, describes the covering torus
`T ×_D μₙ(F)` by the cocycle that the bisector gives, with the relations
`[y₁(a), y₂(b)] = (a, b)ₙ^{B_Q(y₁, y₂)}` and
`y₁(a) · y₂(a) = (y₁ + y₂)(a) · (a, a)ₙ^{D(y₁, y₂)}`. Source
`gan-gao-2018-langlands-weissman-program`.

Gan and Gao pass from the push-out of §3.1 to the cocycle description of §3.3
with the remark that the covering torus inherits the cocycle of the bisector.
The identification of the push-out, defined as a quotient, with the group
defined by the pushed cocycle is `pushoutEquiv`; this module proves it for an
arbitrary Steinberg symbol.
