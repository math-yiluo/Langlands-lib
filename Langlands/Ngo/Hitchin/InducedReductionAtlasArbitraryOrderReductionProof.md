# Proof of the reduction to bundle charts and geometric lifting

The module `Langlands.Ngo.Hitchin.InducedReductionAtlasArbitraryOrderReductionProof` proves
`inducedReductionAtlasArbitraryOrderReduction :
InducedReductionAtlasArbitraryOrderReductionStatement.{u, v, w, e}`. That is, the target
`InducedReductionAtlasArbitraryOrderStatement` follows from

* `UnitPowerBunAtlasStatement` at the index universes `w` and `max w v`
* `ExtensionPresentationStatement`
* `InducedNeutralLiftsStatement`.

The module proves none of these three hypotheses.

## Auxiliary constructions

- `PowerCoordinates.comp D Q : PowerCoordinates J W (I × G)` composes coordinates
  `D : PowerCoordinates J K I` and `Q : PowerCoordinates K W G`. Its projections are
  `Q.proj g ≫ D.proj i` and its inclusions `D.single i ≫ Q.single g`. The diagonal and
  off-diagonal identities reduce to those of `Q` and then `D`. The total identity rewrites
  the sum over `I × G` as a sum over `G` of sums over `I`
  (`Fintype.sum_prod_type_right`), pulls `Q.proj g` and `Q.single g` out of the inner
  sum, and applies `D.total` and then `Q.total`.
- `ReductionAtlas.ofPresentation` builds a `ReductionAtlas X i` from a scheme `U`
  locally of finite type over `k`, families `P : Bun X J.toGrp U` and
  `Q : Bun X K.toGrp U`, an equivariant map `Along` between them, and a proof that `Q` is
  a smooth surjective presentation of `bunStack X K.toGrp`. The atlas is
  `familyAtlasOfPresentation`, whose chart is `U` and whose object is `classOf` of
  `Q`, so the field `obj` holds by `rfl`.
- The private lemmas `familyGroup_affine` and `familyGroup_smooth` show that the pull
  back of an affine (respectively smooth) group to the curve family `U ×_k X` is affine
  (respectively smooth), by stability under base change of the pullback square.
- The private lemma `reductionAtlas_of_source` handles a homomorphism `i : J ⟶ K` of smooth affine
  groups whose underlying morphism is smooth and surjective, with geometric lifting.
  From a presentation of `bunStack X J.toGrp` over `U` locally of finite type, it takes the `J`-family
  `P` (through the inverse of `bunStackEquivalence`). It extends `P` along `i` by
  `FppfTorsor.Along.exists_extension twistedTorsorStatement`, which needs the two pulled
  back groups affine and the target flat and locally of finite presentation (from
  smoothness). `ExtensionPresentationStatement` makes the extension a presentation of
  `bunStack X K.toGrp`, and `ReductionAtlas.ofPresentation` concludes.

## The main proof

After introducing the data of the target, the proof collects the following instances.

* `CurveProperties` gives that `p` is finite, flat, surjective and locally of finite
  presentation.
* `PowerCoordinates.affine` and `.smooth` for `D` and `Q` make `K` and `W` affine and
  smooth.
* The curve `X.left` is smooth over `k` and connected (`GeometricallyConnected`). It is
  therefore irreducible (`irreducibleSpace_of_smooth_connected`) and noetherian, and has
  dimension at most one (`topologicalKrullDim_le_of_smoothOfRelativeDimension`).

`regularNormFibres` gives connected residue fibres of the fixed group and of the norm
kernel at every point of `O`. With `A.neutral_fixed` and `A.neutral_kernel` this gives
`NeutralInclusion` for the two neutral groups. `NeutralInclusion.affine`, from the
affineness of the fixed group (`fixed_affine`) and of the norm kernel (`normKernel_affine`),
makes `A.fixed.group` and `A.kernel.group` affine. They are smooth by `NeutralModel.smooth`.

For the norm, `UnitPowerBunAtlasStatement` applied to `E` and `D` gives a presentation of
`bunStack X K.toGrp`, and `reductionAtlas_of_source` with `A.norm` gives
`ReductionAtlas X A.norm`. It uses `A.norm_smooth`, surjectivity from `A.norm_quotient`,
and the first half of `InducedNeutralLiftsStatement`. For the differences, the same
argument applies to `E` and `PowerCoordinates.comp D Q`, a presentation of
`bunStack X W.toGrp`, with `A.diff`, `A.diff_smooth`, `A.diff_quotient` and the second
half of the lifting statement.
