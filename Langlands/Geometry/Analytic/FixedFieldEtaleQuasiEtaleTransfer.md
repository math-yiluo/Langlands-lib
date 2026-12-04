# Quasi-étale transfer along étale maps over a fixed field

Module `Langlands.Geometry.Analytic.FixedFieldEtaleQuasiEtaleTransfer`. All
declarations are in the namespace `Langlands.Analytic.SpaceOverField`.

`QuasiEtaleTransfer f` (module `VaryingFieldQuasiEtalePostcompose`) is the
hypothesis on an arrow `f : X ⟶ Y` of `SpaceOverField` under which sheaves and
smooth semilinear `G`-sheaves on the compact-probe quasi-étale sites pull back
along `f`. It has two fields. `comp`: for every arrow `a : W ⟶ X`, if `a` is
`varyingFieldQuasiEtale` then so is `a ≫ f`. `cancel`: if `a ≫ f` is
`varyingFieldQuasiEtale` then so is `a`. This module proves both fields for
the arrows that arise as level maps of the Library's analytic towers: étale maps over a fixed
field with Hausdorff source, their scalar extensions, and their images under
the coefficient-equivariant scalar extension.

## Hypothesis

The three transfer theorems take
`hE : GroundFieldExtensionEtaleStatement.{u, u, max u v}` as an explicit
argument. For complete ultrametric normed fields `K` and `L` with a
`NormedAlgebra K L` structure, it says that the change of ground field
`localizedFunctor K L` on the localized analytic categories sends étale arrows
to étale arrows and quasi-étale arrows to quasi-étale arrows. In the scalar
extension theorem, `e : K ⟶ L` is an arrow of `CompleteUltrametricField`, that
is an isometric field embedding, and `hE` is used through
`localizedExtend_etale_quasiEtale e hE` for the normed-algebra structure that
`e` defines. The Library proves the statement as `groundFieldExtensionEtale`
(module `GroundFieldExtensionEtaleProof`). `SemilinearGSpace.forget_map_comm`
does not use `hE`.

## Results

- `quasiEtaleTransfer_fixedFieldMap hE φ hφ hA`. Let `K` be a complete
  ultrametric field, and let `φ : A ⟶ B` be an arrow of
  `K.CompatibleAnalyticCategory` whose image under
  `localizedSaturationFunctor` is `etale`. Let the underlying space of `A` be
  Hausdorff. Then `QuasiEtaleTransfer (fixedFieldMap φ)`.
- `quasiEtaleTransfer_scalarExtendedFunctor_map hE φ hφ hA`. Under the same
  hypotheses on `φ`, and for an arrow `e : K ⟶ L` of complete ultrametric
  fields, `QuasiEtaleTransfer ((scalarExtendedFunctor e).map φ)`.
- `quasiEtaleTransfer_coefficientSemilinearExtension_map hE t ht`. Let
  `t : X' ⟶ X` be an arrow of `(fixedFieldHausdorffProperty K).FullSubcategory`
  (spaces over `K` with Hausdorff underlying space) whose underlying arrow is
  étale on saturated presentations. Then the underlying arrow of the
  `SemilinearGSpace` map `(coefficientSemilinearExtension e hc G φ hφ).map t`
  satisfies `QuasiEtaleTransfer`. Here `hc` is a
  `CoefficientActionContinuityStatement`, `φ : G →* CoefficientAutomorphisms e`
  is a homomorphism from a topological group, and `hφ` asserts continuity of
  its orbit maps on `L`.
- `SemilinearGSpace.forget_map_comm f g`. For a map `f : P ⟶ Q` of semilinear
  `G`-spaces and `g : G`, the underlying arrow of `f` intertwines the actions:
  `(P.obj.ρAut g).asIso.hom ≫ forget.map f = forget.map f ≫ (Q.obj.ρAut g).asIso.hom`.
  It is the commutativity field of the equivariant arrow underlying `f`, and
  holds for every map of semilinear `G`-spaces, with no étaleness or field
  extension hypothesis. It has the form of the equivariance hypothesis `hρ`
  that the pullback functors of `VaryingFieldQuasiEtalePostcompose` require.

## Proofs

Both fields of `quasiEtaleTransfer_fixedFieldMap` start with an arrow
`a : W ⟶ withField K A` of varying-field spaces. For `comp`, `a` is
`varyingFieldQuasiEtale`; for `cancel`, `a ≫ fixedFieldMap φ` is.
`exists_fixedFieldQuasiEtaleRepresentative` (module
`FixedFieldTestNormalization`) normalizes the varying-field quasi-étale arrow
into the fibre over `K`, the field of its target. It supplies a space `V` over
`K`, an arrow `g` over `K` that is quasi-étale on saturated presentations, and
an isomorphism `l : withField K V ≅ W` such that `l.hom` followed by the given
arrow is `fixedFieldMap g`.

**`comp`.** Here `g : V ⟶ A`. `quasiEtale_comp_of_etale` (module
`LocalizedQuasiEtaleLocality`) shows that `g ≫ φ` is quasi-étale on saturated
presentations, so `fixedFieldMap (g ≫ φ)` is `varyingFieldQuasiEtale` by
`varyingFieldQuasiEtale_fixedFieldMap`. Functoriality of
`fixedFieldAnalyticInclusion K` gives
`a ≫ fixedFieldMap φ = l.inv ≫ fixedFieldMap (g ≫ φ)`. The property respects
isomorphisms, so `a ≫ fixedFieldMap φ` is varying-field quasi-étale.

**`cancel`.** Here `g : V ⟶ B` and `l.hom ≫ a ≫ fixedFieldMap φ = fixedFieldMap g`.
Applying `fieldMap` to this equation shows that the field map of `l.hom ≫ a` is
the identity of `K`. `toFixedFieldMap` (module `FixedFieldNormalization`)
therefore gives an arrow `c : V ⟶ A` over `K` with
`fixedFieldMap c = l.hom ≫ a`. Faithfulness of the fibre inclusion gives
`c ≫ φ = g`. The saturated presentation of `A` has Hausdorff underlying space,
because `localizedSaturationFunctor` followed by the space functor of the
saturated presentations is the space functor of `K`
(`localizedSaturationFunctor_spaceFunctor`). Since `φ` is étale, hence
quasi-étale, and `c ≫ φ = g` is quasi-étale, `quasiEtale_of_comp_of_t2Space`
(module `QuasiEtaleHausdorffOverMorphismProof`) shows that `c` is quasi-étale.
Then `a = l.inv ≫ fixedFieldMap c` is varying-field quasi-étale.

**Scalar extension.** `scalarExtendedFunctor e` is `localizedExtend e`
followed by the fibre inclusion over `L`, so its value on `φ` is
`fixedFieldMap ((localizedExtend e).map φ)`. The étale half of
`localizedExtend_etale_quasiEtale e hE φ` (module
`CompatibleGroundFieldExtensionProperties`) keeps the extended arrow étale, and
`t2Space_scalarExtendedSpace` (module `CoefficientSemilinearGSpace`) keeps the
extended source Hausdorff. The first result applies over `L`.

**Coefficient-equivariant extension.** The underlying arrow of
`(coefficientSemilinearExtension e hc G φ hφ).map t` is the scalar extension of
`t.hom`, and the Hausdorff hypothesis on `X'` is `X'.property`. The second
result applies.

**Intertwining.** `forget_map_comm` is the `comm` field of the underlying
equivariant map of `f`.

## Relation to the sources

For `k`-analytic spaces over a fixed field, Berkovich proves that composites of
quasi-étale morphisms are quasi-étale (Lemma 3.1(i)) and that an `X`-morphism
between two spaces quasi-étale over `X` is quasi-étale (Lemma 3.1(ii)). Étale
morphisms are quasi-étale (§3, p. 543). Those statements give both fields of
`QuasiEtaleTransfer` for a quasi-étale morphism in Berkovich's setting. The
module proves the corresponding statements for the Library's varying-field
property `varyingFieldQuasiEtale`, through the fixed-field normalization of
test arrows. The Library proves the analogue of Lemma 3.1(ii) used here when
the middle space is Hausdorff, which is why the source `A` of `φ` is assumed
Hausdorff. Preservation of étale morphisms under ground-field extension is
Berkovich 1993, Corollary 3.3.8. The module assumes `φ` étale; it does not
treat quasi-étale level maps.

## Sources

- V. G. Berkovich, *Vanishing cycles for formal schemes*, Invent. Math. 115
  (1994), 539–571, §3. The definition of quasi-étale morphisms and the remark
  that étale morphisms are quasi-étale are on printed p. 543, Lemma 3.1 on
  printed p. 544 (PDF pp. 5–6). Literature ID
  `berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
  `f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
- V. G. Berkovich, *Étale cohomology for non-Archimedean analytic spaces*,
  Publ. Math. IHÉS 78 (1993), Corollary 3.3.8, printed p. 63 (PDF p. 60), for
  preservation of étale morphisms under ground-field extension. Literature ID
  `berkovich-1993-etale-cohomology`, SHA-256
  `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
