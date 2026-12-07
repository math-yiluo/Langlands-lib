# Proof of resolution of singularities over the complex numbers

`Langlands.AlgebraicGeometry.resolutionOfSingularities` proves the Library proposition
`Langlands.AlgebraicGeometry.ResolutionOfSingularitiesStatement`, imported from
`Langlands.AlgebraicGeometry.ResolutionOfSingularities`. Its type is exactly that closed
proposition.

```lean
theorem resolutionOfSingularities : ResolutionOfSingularitiesStatement
```

The module is the bridge of the Library to the copy of the Lean library hironaka kept in
`Hironaka/` (see `notes/library/roots-and-import-rule.md`): it imports three modules of the
copy and states and proves in the Library's notions what it takes from them.

## Statement proved

For every scheme \(P\) of finite type over \(\mathbf C\) there are a scheme \(P'\) smooth
over \(\mathbf C\) and a proper morphism \(\pi\colon P'\to P\) over \(\mathbf C\) such that,
for every open \(U\subseteq P\) smooth over \(\mathbf C\), the restriction
\(\pi^{-1}(U)\to U\) is an isomorphism, and \(\pi^{-1}(U)\) is dense in \(P'\) when \(U\)
is dense in \(P\). Over \(\mathbf C\) this is a consequence of Kollár's Theorem 36,
clauses (1)–(3), for one scheme, and asserts no functoriality. Kollár's theorem gives in
addition an actual blow-up sequence, and its clause (3) says that the inverse image of the
singular locus is a simple normal crossing divisor. The proof uses that clause only to get the
boundary dimension estimate behind density (step 3 below). The page of
`Langlands.AlgebraicGeometry.ResolutionOfSingularities` compares the statement with Kollár's
theorem.

## What is taken from the copy

The copy's theorem `AlgebraicGeometry.exists_functorial_resolution` (Kollár's Theorem 36) gives
a family `BR` of blow-up sequences, `BR k X : Scheme.BlowUpSequence X.obj.left` for every
field `k` of characteristic zero and every input `X : ReducedEquidimensionalScheme k`, such
that

- every `BR k X` is a strong resolution (`Scheme.BlowUpSequence.IsStrongResolution`): with
  `Π := (BR k X).composite`, the last stage is smooth over `k`, `Π` is projective and an
  isomorphism over a dense open, `Π` is an isomorphism over the smooth locus of `X` over `k`
  (`isIso_restrict_smoothLocus`), and the inverse image under `Π` of the complement of the
  smooth locus is the support of a simple normal crossing divisor
  (`isSncDivisor_preimage`, `Scheme.IsSncDivisor`);
- `BR k` commutes with smooth morphisms (`CommutesWithSmoothMorphisms`): for a morphism of
  inputs `h : Y ⟶ X` with smooth underlying morphism, `BR k Y` is the pullback of `BR k X`
  along `h` with its empty blow-ups deleted (`eq_eraseEmpty_pullback`).

The inputs `ReducedEquidimensionalScheme k` are the objects of the copy's `AlgScheme k`
(schemes separated and of finite type over `Spec k`) that are reduced and whose smooth locus
has a single relative dimension. The copy states the theorem only for them, so the proof
applies it to the nonempty affine opens of integral schemes, and uses the commutation with
open immersions to glue.

## Proof

The proof applies `resolutionOfSingularities_of_integral`
(`Langlands.AlgebraicGeometry.ResolutionReduction`), which reduces the statement to giving a
`SmoothLocusResolution f` for every integral scheme `X` with a morphism
`f : X ⟶ Spec (.of ℂ)` locally of finite type and quasi-compact. Such a resolution is built
by `SmoothLocusResolution.ofNonemptyAffineOpens` (same module) from a model for every
nonempty affine open `U` of `X` and pullback squares for the inclusions `U ≤ V`.

1. **Inputs.** `affineOpenInput f U` is the affine open `U`, with structure morphism
   `U.ι ≫ f`, as an object of `ReducedEquidimensionalScheme k` for a field `k` of
   characteristic zero. The morphism `U.ι ≫ f` is of finite type, quasi-compact because both
   schemes are affine (`isAffineHom_of_isAffine`), and separated
   (`IsSeparated.of_isAffineHom`). A nonempty open of an integral scheme is integral
   (`isIntegral_of_isOpenImmersion`), and the copy's
   `Hironaka.Resolution.isReducedEquidimensional_of_isIntegral` makes an integral scheme
   locally of finite type over `k` an input.
2. **Models.** `SmoothLocusResolution.ofStrongResolution S hS` turns a strong resolution `S`
   of an object `X` of `AlgScheme k` into a smooth-locus resolution with source the last stage
   `S.last` and map `S.composite`, by `SmoothLocusResolution.ofBoundaryDimension`
   (`Langlands.AlgebraicGeometry.ResolutionBoundary`). Smoothness of the source and the
   isomorphism over the smooth locus are fields of `hS`. Properness is the copy's
   `Scheme.BlowUpSequence.isProper_composite` (`Hironaka.Scheme.BlowUpSequence.Triple`): `X`
   is locally Noetherian, being locally of
   finite type over a field (`LocallyOfFiniteType.isLocallyNoetherian`), and the blow-ups of a
   locally Noetherian scheme are proper. The remaining hypothesis of
   `ofBoundaryDimension`, that the local ring at every point over the singular locus has
   nonzero Krull dimension, is `ringKrullDim_stalk_ne_zero_of_isSncDivisor` applied to
   `hS.isSncDivisor_preimage`.
3. **Points of a simple normal crossing divisor.** `ringKrullDim_stalk_ne_zero_of_isSncDivisor`
   proves that a point `y` on the support of a simple normal crossing divisor `F` in the sense
   of the copy has a local ring of nonzero Krull dimension. The support of `F` is the
   supremum of the supports of its finitely many components; the union of these supports is
   closed, so `y` lies on some component `i`. The simple normal crossing condition at `y`
   (`Scheme.DivisorFamily.IsSncAt`) gives a regular system of parameters `z : Fin n → 𝒪_{X,y}`,
   whose length `n` is the Krull dimension of `𝒪_{X,y}`
   (`IsLocalRing.HironakaIsRegularSystemOfParameters`), and an assignment of a coordinate
   index in `Fin n` to each component through `y`. Its value at `i` is an element of `Fin n`,
   so `n ≠ 0`.
4. **The model of an affine open.** For a nonempty affine open `U` the model is
   `SmoothLocusResolution.ofStrongResolution (BR ℂ (affineOpenInput f U)) _`.
5. **Pullback squares.** For nonempty affine opens `U ≤ V`, the inclusion
   `X.homOfLE hUV` is a morphism `affineOpenInput f U ⟶ affineOpenInput f V` of inputs, and
   it is smooth since it is an open immersion. So
   `BR ℂ (affineOpenInput f U)` is the pullback of `BR ℂ (affineOpenInput f V)` along the
   inclusion with its empty blow-ups deleted. `exists_isPullback_composite_of_eq_eraseEmpty`
   shows that in this situation, for a flat `h : Y ⟶ X`, sequences `S` on `X` and
   `T = (S.pullback h).eraseEmpty` on `Y`, there is a map `T.last ⟶ S.last` making a pullback
   square with `T.composite`, `S.composite` and `h`. The copy's
   `AlgebraicGeometry.isPullback_pullbackStageHom` at the last index gives the square for
   `S.pullback h`, after the copy's `AlgebraicGeometry.pullbackStageIdx_last` identifies the
   transported last index with the last index of `S.pullback h`. The copy's
   `Hironaka.Sequence.eraseEmptyLastIso` identifies the last stage of `T` with that of
   `S.pullback h` over `Y` (`Hironaka.Sequence.eraseEmptyLastIso_hom_comp_composite`), and
   pasting this isomorphism square with the pullback square gives the result.

The theorem depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Declarations

The module declares, in the namespace `Langlands.AlgebraicGeometry`:

- `ringKrullDim_stalk_ne_zero_of_isSncDivisor`: the local ring at a point of the support of a
  simple normal crossing divisor in the sense of the copy has nonzero Krull dimension;
- `SmoothLocusResolution.ofStrongResolution`: the smooth-locus resolution given by a strong
  resolution in the sense of the copy;
- `exists_isPullback_composite_of_eq_eraseEmpty`: the pullback square of the composites of a
  sequence and of its flat pullback with the empty blow-ups deleted;
- `affineOpenInput`: a nonempty affine open of an integral scheme of finite type over a field
  of characteristic zero as an input of the copy's Theorem 36;
- `resolutionOfSingularities`: the proof of `ResolutionOfSingularitiesStatement`.

## Declarations used

From the copy (`Hironaka/`, module system files), through the imported modules
`Hironaka.Resolution.Algebraic.Kol07.Thm36.Theorem36`,
`Hironaka.Resolution.Algebraic.Kol07.Thm36.LastIsoTransport` and
`Hironaka.Scheme.BlowUpSequence.Pullback`:

- `AlgebraicGeometry.exists_functorial_resolution`, with `AlgebraicGeometry.AlgScheme`,
  `AlgebraicGeometry.ReducedEquidimensionalScheme`,
  `AlgebraicGeometry.CommutesWithSmoothMorphisms`,
  `AlgebraicGeometry.Scheme.BlowUpSequence.IsStrongResolution` and
  `AlgebraicGeometry.Scheme.IsSncDivisor` (`Hironaka.Scheme.Resolution.Defs`);
- `Hironaka.Resolution.isReducedEquidimensional_of_isIntegral`;
- `AlgebraicGeometry.Scheme.BlowUpSequence` with `last`, `composite`, `stage`, `stageMap`,
  `pullback`, `eraseEmpty` (`Hironaka.Scheme.BlowUpSequence.Defs`) and
  `AlgebraicGeometry.Scheme.BlowUpSequence.isProper_composite`;
- `AlgebraicGeometry.isPullback_pullbackStageHom`, `AlgebraicGeometry.pullbackStageIdx_last`;
- `Hironaka.Sequence.eraseEmptyLastIso`, `Hironaka.Sequence.eraseEmptyLastIso_hom_comp_composite`;
- `AlgebraicGeometry.Scheme.DivisorFamily`, its `support`, `IsSnc` and `IsSncAt`
  (`Hironaka.Scheme.Snc.Defs`), and `IsLocalRing.HironakaIsRegularSystemOfParameters`
  (`Hironaka.Algebra.Local.Defs`), the copy's `IsRegularSystemOfParameters` under the renaming
  recorded in `licenses/Hironaka/RENAMES.tsv`.

From the Library: `ResolutionOfSingularitiesStatement`, `SmoothLocusResolution`,
`SmoothLocusResolution.ofBoundaryDimension`, `SmoothLocusResolution.ofNonemptyAffineOpens` and
`resolutionOfSingularities_of_integral`. From Mathlib: `isIntegral_of_isOpenImmersion`,
`IsSeparated.of_isAffineHom`, `LocallyOfFiniteType.isLocallyNoetherian`,
`isClosed_iUnion_of_finite`, and the smoothness and flatness of open immersions.

## Sources

- J. Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3,
  Theorem 36 (Resolution of singularities, III), p. 25, and Definition 24 (simple normal
  crossing divisors), p. 18.
- The proof of Theorem 36 in Lean is that of hironaka (https://github.com/resolutionorg/hironaka,
  tag `v4.35.0`, commit `044d89c9455859446fc5e986667319f910e15f4b`, Apache-2.0), file
  `Hironaka/Resolution/Algebraic/Kol07/Thm36/Theorem36.lean`, which reaches this module through
  the copy of that library kept in `Hironaka/`.
