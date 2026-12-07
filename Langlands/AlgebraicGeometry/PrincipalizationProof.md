# Proof of principalization in the form of supports

`Langlands.AlgebraicGeometry.principalization` proves
`Langlands.AlgebraicGeometry.PrincipalizationStatement`, defined in
`Langlands.AlgebraicGeometry.Principalization`.

```lean
theorem principalization : PrincipalizationStatement
```

The module is the bridge file of the Hironaka copy (`Hironaka/`): it is the Library file that
imports the copy, and other Library files that need principalization import this module.

## Statement proved

Let \(Y\) be a smooth scheme over \(\mathbb C\) whose structure morphism is quasi-compact, and let
\(V\subseteq Y\) be a dense open subscheme. Then there are a smooth scheme \(R\) over \(\mathbb C\)
and a proper morphism \(\pi : R\to Y\) over \(\mathbb C\) such that \(\pi\) restricts to an
isomorphism \(\pi^{-1}(V)\to V\), and the open immersion of \(\pi^{-1}(V)\) into \(R\) is the
complement of a strict normal crossings divisor in the étale-chart sense of
`IsStrictNormalCrossingsComplement`. No separatedness and no constant relative dimension is
assumed of \(Y\). In Lean:

```lean
def PrincipalizationStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [Smooth Y.hom] [QuasiCompact Y.hom] (V : Y.left.Opens),
    Dense (V : Set Y.left) →
      ∃ (R : Over (Spec (.of ℂ))) (_ : Smooth R.hom) (π : R ⟶ Y) (_ : IsProper π.left),
        IsIso (π.left ∣_ V) ∧
          IsStrictNormalCrossingsComplement
            (Over.homMk (π.left ⁻¹ᵁ V).ι rfl :
              Over.mk ((π.left ⁻¹ᵁ V).ι ≫ R.hom) ⟶ R)
```

## Proof

The input from the copy is `AlgebraicGeometry.exists_functorial_principalization`, Kollár's
Theorem 35 in the copy's formulation. It gives, for every field \(k\) of characteristic zero, a
functor `BP k` assigning a blow-up sequence to each triple `T : Triple k` such that `T` is
principalized by `BP k T` (`Triple.IsPrincipalizedBy`: smooth centres with simple normal crossings
with the boundary, the extended ideal is the ideal of a simple normal crossing divisor, and the
composite is an isomorphism over the complement of the support of the ideal and the singular
locus of the boundary), and such that `BP k` commutes with smooth morphisms. A triple of the copy
has an ambient scheme that is separated, of finite type and smooth of one relative dimension over
\(k\), an ideal sheaf with nonzero stalks, and a simple normal crossing divisor family as
boundary.

1. **Reduction to one relative dimension.** `principalization_of_constantRelativeDimension`
   (module `Langlands.AlgebraicGeometry.PrincipalizationDimensionReduction`) reduces the theorem to
   `PrincipalizationConstantRelativeDimensionStatement`, the same assertion for \(Y\) smooth of
   relative dimension \(n\) over \(\mathbb C\). The private theorem
   `principalization_constantRelativeDimension` proves it.
2. **The affine cover.** The scheme \(Y\) is Noetherian. The copy's `affineCoverDesc` is the map
   \(g : Y'\to Y\) from the disjoint union of a finite affine open cover, and `affineCoverFst`,
   `affineCoverSnd` are the projections \(\tau_1,\tau_2\) of its kernel pair \(Y''\), a cartesian
   square by `isPullback_affineCoverFst_affineCoverSnd`. The map \(g\) is surjective, smooth of
   relative dimension zero and quasi-compact, and it is a local isomorphism because its
   restriction to each summand is the open immersion of the cover (Mathlib's `sigmaOpenCover`,
   the copy's `ι_comp_affineCoverDesc`). It is separated by the copy's
   `Hironaka.Sequence.openImmersionCoprods_isSeparated`, so \(\tau_1\) is quasi-compact and
   separated by base change. The morphism \(Y'\to\operatorname{Spec}\mathbb C\) is affine, hence
   separated, and so is its composite with \(\tau_1\). So \(Y'\) and \(Y''\) are separated, of
   finite type and smooth of relative dimension \(n\) over \(\mathbb C\).
3. **The two triples.** Let \(I\) be the vanishing ideal of the closed complement of \(V\). The
   complement of the support of \(g^{*}I\) is \(g^{-1}(V)\), and that of the support of
   \(\tau_1^{*}g^{*}I\) is \((g\tau_1)^{-1}(V)\); both are dense, because \(g\) and \(g\tau_1\) are
   open maps. A private lemma (step 7) gives these ideals nonzero stalks. With the empty divisor
   family as boundary, simple normal crossing on a smooth scheme by the copy's
   `isSnc_empty_of_smooth`, they form triples \(T'\) on \(Y'\) and \(T''\) on \(Y''\), and
   \(\tau_1,\tau_2\) are morphisms of triples \(T''\to T'\) (the copy's `empty_comap` for the
   boundaries).
4. **Theorem 35 on the cover.** Let \(S'\) be `BP ℂ T'`. Since \(\tau_1\) and \(\tau_2\) are smooth
   and surjective, commutation with smooth morphisms
   (`CommutesWithSmoothMorphisms.eq_pullback_of_surjective`) makes both pullbacks
   \(\tau_1^{*}S'\) and \(\tau_2^{*}S'\) equal to `BP ℂ T''`. From `T'.IsPrincipalizedBy S'`:
   - the centres are smooth, so the final stage is smooth of relative dimension \(n\) over
     \(\mathbb C\) (the copy's `IsSmooth.smoothOfRelativeDimension_stageMap`);
   - the empty boundary has empty singular locus, so the composite \(\pi'\) of \(S'\) is an
     isomorphism over \(g^{-1}(V)\);
   - the extended ideal \(\pi'^{*}g^{*}I\) is the ideal of a simple normal crossing divisor, and
     the complement of its support is \(\pi'^{-1}(g^{-1}(V))\). By the private theorem
     `isStrictNormalCrossingsComplement_of_sncIdeal` (step 6), this open is a strict normal
     crossings complement.
5. **Descent to \(Y\).** The copy's `Scheme.BlowUpSequence.exists_pullback_eq_of_kernelPair`,
   applied to the cover \(g\), its kernel pair and the equality of step 4, gives a blow-up sequence
   \(S\) on \(Y\) with \(g^{*}S = S'\); this is the descent along an affine cover in the proof of
   Kollár's Proposition 37. The square formed by the final stages of \(g^{*}S\) and \(S\) is
   cartesian (the copy's `isPullback_pullbackStageHom` at the last stage, with
   `pullbackStageIdx_last`). `principalization_openDescent` (module
   `Langlands.AlgebraicGeometry.PrincipalizationOpenDescent`) then transfers smoothness over
   \(\mathbb C\), the isomorphism over \(V\) and the strict normal crossings complement condition
   from \(\pi'\) to the composite \(\pi\) of \(S\). The composite \(\pi\) is proper by the copy's
   `Scheme.BlowUpSequence.isProper_composite`, as \(Y\) is locally Noetherian. The pair
   \((R,\pi)\), with \(R\) the final stage of \(S\) over \(\mathbb C\), is the required one.
6. **Strict normal crossings in charts.** Let \(f : X\to\operatorname{Spec}\mathbb C\) be smooth of
   relative dimension \(n\), and let \(J=\prod_j F_j^{a_j}\) for a simple normal crossing family
   \((F_j)\) (the copy's `IsIdealOfSncDivisor`). The scheme \(X\) is Jacobson, so by
   `IsStrictNormalCrossingsComplement.of_closedPoints` it suffices to give a chart at each closed
   point \(x\). Simple normal crossing at \(x\) gives a regular system of parameters of the stalk
   in which each \(F_j\) through \(x\) is cut out by one parameter. The stalk has dimension \(n\)
   (the copy's `Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed`), so there
   are \(n\) parameters. The copy's `exists_etaleCoordinatesAdapted_of_snc` is applied with the
   zero ideal sheaf `⊥` as its subscheme input, which is the whole ambient scheme \(X\), defined
   by an empty set of coordinates. It gives an affine open \(U\ni x\) with étale coordinates
   \(v_1,\dots,v_n\) such that each \(F_j\) through \(x\) is generated on \(U\) by one \(v_i\) and
   each other \(F_j\) is the unit ideal on \(U\). By `preimage_complement_support_eq_basicOpen`
   (module `Langlands.AlgebraicGeometry.PrincipalizationChart`), the part of the complement of the
   support of \(J\) inside \(U\) is the basic open of a product of some of the \(v_i\). By
   `homOfVector_comp_specIso` of the same module, the coordinate morphism
   `AffineSpace.homOfVector` followed by the isomorphism `AffineSpace.SpecIso` is the copy's
   étale coordinate morphism, so it is étale after composing with the inverse isomorphism.
7. **Nonzero stalks.** The private theorem `isNonzeroEverywhere_of_dense_compl_support`: on a
   locally Noetherian scheme, an ideal sheaf whose support has dense complement has a nonzero
   stalk at every point (the copy's `IsNonzeroEverywhere`). If the stalk at \(x\) were zero, the
   finitely many generators of the ideal over an affine neighbourhood \(U\) of \(x\) would have
   zero germs at \(x\) (the copy's `stalkIdeal_eq_map_germ`) and hence vanish on an open
   neighbourhood of \(x\) (Mathlib's `TopCat.Presheaf.germ_eq`). That neighbourhood meets the
   complement of the support, by density, at a point where the stalk would then be both zero and
   the unit ideal (the copy's `stalkIdeal_eq_top_of_notMem_support`).

The theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Declarations used

From the Hironaka copy (module system files under `Hironaka/`; names as in the copy, see
`licenses/Hironaka/RENAMES.tsv`):

- `AlgebraicGeometry.exists_functorial_principalization`
  (`Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.FunctorClauses`), Kollár's
  Theorem 35;
- `AlgebraicGeometry.Triple`, `AlgebraicGeometry.Triple.IsPrincipalizedBy`,
  `AlgebraicGeometry.CommutesWithSmoothMorphisms` (`Hironaka.Scheme.Resolution.Defs`);
- `AlgebraicGeometry.Scheme.BlowUpSequence.exists_pullback_eq_of_kernelPair`
  (`Hironaka.Resolution.Algebraic.Kol07.GlobalizeDescent`) and
  `Hironaka.Sequence.openImmersionCoprods_isSeparated`
  (`Hironaka.Resolution.Algebraic.Kol07.Globalize`);
- `AlgebraicGeometry.affineCoverDesc`, `affineCoverFst`, `affineCoverSnd` and their properties
  (`Hironaka.Scheme.BlowUpSequence.AffineCover`);
- `AlgebraicGeometry.isPullback_pullbackStageHom`, `AlgebraicGeometry.pullbackStageIdx_last`
  (`Hironaka.Scheme.BlowUpSequence.Pullback`), `AlgebraicGeometry.empty_comap`
  (`Hironaka.Scheme.BlowUpSequence.PullbackInduced`),
  `AlgebraicGeometry.Scheme.BlowUpSequence.isProper_composite`
  (`Hironaka.Scheme.BlowUpSequence.Triple`) and
  `AlgebraicGeometry.IsSmooth.smoothOfRelativeDimension_stageMap`
  (`Hironaka.Scheme.BlowUpSequence.InducedData`);
- `AlgebraicGeometry.Scheme.DivisorFamily.empty`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsIdealOfSncDivisor` (`Hironaka.Scheme.Snc.Defs`),
  `AlgebraicGeometry.isSnc_empty_of_smooth` (`Hironaka.Scheme.Snc.EmptyFamily`) and
  `AlgebraicGeometry.exists_etaleCoordinatesAdapted_of_snc` (`Hironaka.Scheme.Snc.SpreadSnc`);
- `AlgebraicGeometry.Scheme.IdealSheafData.IsNonzeroEverywhere` (`Hironaka.Scheme.IdealSheaf.Defs`),
  `stalkIdeal_eq_map_germ` (`Hironaka.Scheme.IdealSheaf.StalkIdeal`),
  `stalkIdeal_eq_top_of_notMem_support` (`Hironaka.Scheme.BlowUp.Descent`) and
  `exists_affineOpens_mem` (`Hironaka.Scheme.BlowUp.InvertibleSheaf`), all in the namespace
  `AlgebraicGeometry.Scheme.IdealSheafData`;
- `AlgebraicGeometry.Scheme.ringKrullDim_stalk_of_smoothOfRelativeDimension_of_isClosed`
  (`Hironaka.Algebra.RegularSmooth.SchemeForms`).

From the Library: `PrincipalizationStatement` (`Langlands.AlgebraicGeometry.Principalization`);
`PrincipalizationConstantRelativeDimensionStatement` and
`principalization_of_constantRelativeDimension`
(`Langlands.AlgebraicGeometry.PrincipalizationDimensionReduction`);
`principalization_openDescent` (`Langlands.AlgebraicGeometry.PrincipalizationOpenDescent`);
`preimage_complement_support_eq_basicOpen` and `homOfVector_comp_specIso`
(`Langlands.AlgebraicGeometry.PrincipalizationChart`);
`IsStrictNormalCrossingsComplement.of_closedPoints`
(`Langlands.AlgebraicGeometry.NormalCrossingsComplementLocal`).

The module imports the three Library modules `PrincipalizationChart`,
`PrincipalizationDimensionReduction` and `PrincipalizationOpenDescent`, and the two modules
`Hironaka.Resolution.Algebraic.Kol07.Thm35.Principalization.FunctorClauses` and
`Hironaka.Scheme.BlowUpSequence.AffineCover` of the copy.

## Sources

- J. Kollár, *Resolution of singularities — Seattle lecture*,
  [arXiv:math/0508332v3](https://arxiv.org/abs/math/0508332v3): Theorem 35 (principalization of
  ideals), pp. 24–25, used with empty boundary \(E=\emptyset\); the proof of Proposition 37, p. 26,
  for the descent along an affine cover.
- The proofs of Theorem 35 and of the descent in Lean are those of the Hironaka copy (hironaka,
  https://github.com/resolutionorg/hironaka, commit `044d89c9455859446fc5e986667319f910e15f4b`,
  Apache-2.0), kept in `Hironaka/` under the source's own paths.
