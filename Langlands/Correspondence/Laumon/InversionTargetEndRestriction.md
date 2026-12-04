# Restriction of the reflected, twisted zero extension to a punctured end

The module `Langlands.Correspondence.Laumon.InversionTargetEndRestriction`, namespace
`Langlands.Henniart.Laumon`, constructs for every end of the line and every shift the natural
isomorphism

`a'^*(𝓗^{-n}(a^*(j_!F[n]) ⊗ ℚ̄_ℓ(-1))|η_e)(1) ≅ F|η_e`

of lisse sheaves on the punctured trait `η_e`, natural in the lisse sheaf `F` on `𝔾_m`.

## Origin

G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987). Théorème (1.2.2.1), p. 141, identifies the double
Fourier–Deligne transform of `K` with `a_*K(-r)`, where `r` is the rank of the vector bundle and
`a` is the opposite of the canonical isomorphism with the bidual; Corollaire (1.2.2.3), p. 143,
gives the quasi-inverse `a^*𝓕'(−)(r)`. For the line, `r = 1` and `a(x) = -x`. Since `a` is an
involution, `a_* = a^*`, so the double transform is `K ↦ a^*K(-1)`.

In (2.5.6), p. 169, Laumon applies the inversion formula to the unshifted zero extension `j_!F`
of the canonical extension `F` (a sheaf in degree `0`): `a^*𝓕'(𝓕(j_!F))(1) ≅ j_!F`. Since
`a^*(j_!F)(-1)` is again an extension by zero, its restriction to a punctured trait is the
reflected, twisted restriction of `F`. The exchanged-case formulation of the Library
(`LocalFourierExchangedCompositionStatement`, module
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction`) uses a perverse
normalization instead: it takes the zero extension of `F` shifted by `1` and reads the result in
cohomological degree `-1`. This module covers both normalizations. Its isomorphism is the
restriction calculation for `a^*(j_!F[n])(-1)` with cohomology in degree `-n`, for every
`n : ℤ`, with the reflection and the twist moved to the other side. It contains no Fourier
transform. Laumon's unshifted normalization is the case `n = 0`. The case
`e = .dualInfinity`, `n = 1`, with the Library's shift, is
`InversionTargetInfinityRestrictionStatement` (module
`Langlands.Correspondence.Laumon.LocalFourierExchangedCompositionReduction`).

## Notation

`k` is a finite field, `ℓ ≠ char k` a prime, `Λ = Profinite.padicAlgClRingObj ℓ` the condensed
coefficient ring `ℚ̄_ℓ`, `e : FourierEnd` an end and `n : ℤ`. Further:

- `A = fourierLine k`, `𝔾_m = gmOpen k`, and `j` the open immersion of `𝔾_m` in `A`
  (`openOverHom (fourierLine k) (gmOpen k)`);
- `j_!` = `zeroExtensionFunctor k ℓ (fourierLine k) (gmOpen k)`, from lisse sheaves on `𝔾_m` to
  bounded constructible complexes `Dᵇc(A)` (module
  `Langlands.Correspondence.Laumon.FourierEndFunctors`);
- `a = fourierNegation k`, with derived pullback `boundedConstructibleUpperStar Λ ℓ a` on
  `Dᵇc(A)` and pullback `CondensedRing.upperStar Λ a.left` on module objects;
- `ℚ̄_ℓ(d) = tateTwist X ℓ d`, a module object over `Λ_X`, and
  `boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0`, the twist `ℚ̄_ℓ(-1)` in degree `0`;
- `P = puncturedEnd k e = Spec (endField k)`, `ε = puncturedEndToLine k e : P → A`,
  `ε_G = puncturedEndToGm k e : P → 𝔾_m` (so `ε = ε_G ≫ j`) and
  `a' = puncturedEndReflection k e`;
- `E_X = adicSheafEquivCondensedMod ℓ X`, the equivalence of `ℓ`-adic sheaves on `X` with module
  objects over `Λ_X`;
- `𝓗^m(K)|η_e` = `lineEndCohomologyFunctor k ℓ e m`, the lisse sheaf `ε^* E_A⁻¹(𝓗^m(K))`;
- `W ↦ a'^*W(1)` = `localFourierReflectionTateFunctor ℓ e`, which pulls back along `a'` and
  tensors with the Tate line `localFourierEndTateLine ℓ e = E_P⁻¹(ℚ̄_ℓ(1))` through
  `CategoryTheory.Mod.tensorLeft` (module `Langlands.Correspondence.Laumon.LocalFourierInverse`);
- `F|η_e` = `gmEndRestriction k ℓ e`, the pullback along `ε_G`.

## Main definition

- `inversionTargetEndRestrictionIso k ℓ e n`:

  `(j_! ⋙ [n]) ⋙ (a^* ⋙ (− ⊗ ℚ̄_ℓ(-1))) ⋙ lineEndCohomologyFunctor k ℓ e (-n) ⋙
  localFourierReflectionTateFunctor ℓ e ≅ gmEndRestriction k ℓ e`.

  It needs no hypothesis beyond `[Field k] [Fintype k] [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]`:
  no additive character and no `LocalFourierSystem`.

## Construction

The lisse sheaves form a full subcategory of the `ℓ`-adic sheaves, so it suffices to construct
the isomorphism after the inclusion `ι` (`ObjectProperty.fullyFaithfulι`). The abstract lemma
`pastingIso` pastes seven natural isomorphisms; in terms of the functors above they say:

1. **Definitions** (`lineEndCohomologyFunctorCompιIso`,
   `localFourierReflectionTateFunctorCompιIso`, `gmEndRestrictionCompιIso`). After `ι`, the
   three functors are `K ↦ ε^*ᵃ E_A⁻¹(𝓗^m K)`, `W ↦ a'^*ᵃW ⊗ E_P⁻¹(ℚ̄_ℓ(1))` and
   `F ↦ ε_G^*ᵃF`. The first is `ObjectProperty.liftCompιIso`, the other two hold by definition.
2. **Shift, reflection and twist** (`shiftReflectionTwistHomologyIso`):
   `𝓗^{-n}(a^*(K[n]) ⊗ ℚ̄_ℓ(-1)) ≅ a^*𝓗⁰(K) ⊗ ℚ̄_ℓ(-1)` in module objects. Tensoring with
   `ℚ̄_ℓ(-1)` in degree `0` commutes with `𝓗^m` (`tensorRightTateTwistHomologyIso`): the
   inclusion of `Dᵇc` is monoidal, `ℚ̄_ℓ(-1)` is flat (`isLocallyFree_tateTwist`), so the derived
   tensor product with it is the degreewise one (`derivedTensorRightSingleIso`, module
   `Langlands.Correspondence.Laumon.WeilTensorDegreeZero`), and an exact functor commutes with
   cohomology (`Functor.mapDerivedCategoryHomologyFunctorIso`). The cohomology sheaves commute
   with pullback (`homologyUpperStarComparison`, module
   `Langlands.Correspondence.Laumon.CohomologySheafRestriction`). The inclusion of `Dᵇc` commutes
   with shifts, and `𝓗^{-n}(K[n]) ≅ 𝓗⁰(K)` (`Functor.shiftIso` of the homology functor).
3. **Change of model** (`endAdicModelIso`):
   `E_A⁻¹ ⋙ ε^*ᵃ ⋙ a'^*ᵃ ⋙ (− ⊗ E_P⁻¹ℚ̄_ℓ(1)) ≅ ε^* ⋙ a'^* ⋙ (− ⊗ ℚ̄_ℓ(1)) ⋙ E_P⁻¹`. Pullback
   of `ℓ`-adic sheaves corresponds to pullback of module objects
   (`upperStarCondensedModInverseIso` of weil-conjectures, applied to `ε` and to `a'`). The
   coequalizer tensor product of `ℓ`-adic sheaves corresponds to the monoidal tensor product of
   module objects (`adicSheafEquivCondensedModInverseTensorLeftIso`, module
   `Langlands.Sheaf.AdicModelTensorLeft`).
4. **Cancellation** (`endReflectionTwistCancelIso`):
   `a'^*(ε^*(a^*M ⊗ ℚ̄_ℓ(-1))) ⊗ ℚ̄_ℓ(1) ≅ ε^*M`, by the abstract `twistCancelPasting` from:
   - `tensorRightTateTwistUpperStarIso`: `g^*(M ⊗ ℚ̄_ℓ(d)) ≅ g^*M ⊗ ℚ̄_ℓ(d)` for a map `g` to a
     scheme over `Spec k`, from the strong monoidal pullback (`Functor.Monoidal.commTensorRight`)
     and `g^*ℚ̄_ℓ(d) ≅ ℚ̄_ℓ(d)` (`upperStarTateTwistIso` of weil-conjectures); applied to `ε` and
     to `a'`;
   - `tensorRightTateTwistNegOneOneIso`: `(M ⊗ ℚ̄_ℓ(-1)) ⊗ ℚ̄_ℓ(1) ≅ M`, from
     `ℚ̄_ℓ(1) ⊗ ℚ̄_ℓ(-1) ≅ ℚ̄_ℓ` (`tateTwistTensorNegIso`, module
     `Langlands.Correspondence.Laumon.ArithmeticTateTensorInverse`) and the braiding;
   - `endReflectionPullbackCancelIso`: `a'^*ε^*a^* ≅ ε^*`, from the composition of pullbacks
     (`CondensedRing.upperStarComp`) and `a' ≫ ε ≫ a = ε`
     (`puncturedEndReflection_comp_puncturedEndToLine_comp_fourierNegation`, module
     `Langlands.Correspondence.Laumon.PuncturedEndReflectionSquare`).
5. **Restriction of a zero extension** (`zeroExtensionEndRestrictionIso`):
   `E_P⁻¹ ε^*𝓗⁰(j_!F) ≅ ε_G^*ᵃF`, by the abstract `zeroExtensionPasting` and
   `lisseHomologyPasting` from:
   - `puncturedEndToLineUpperStarFactorIso`: `ε^* ≅ j^* ⋙ ε_G^*`, from `ε = ε_G ≫ j`
     (`IsOpenImmersion.lift_fac`);
   - `homologyUpperStarComparison` for `j`: `j^*𝓗⁰ ≅ 𝓗⁰ j^*`;
   - `gmZeroExtensionUnitIso`: the unit `𝟭 ≅ j_! ⋙ j^*` of the adjunction
     `boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction` is an isomorphism;
   - `lisseComplexFunctorCompιIso`: a lisse sheaf on `𝔾_m`, as a complex, is
     `E_{𝔾_m}(F)` in degree `0`, and `𝓗⁰` of a complex in degree `0` is its term
     (`DerivedCategory.singleFunctorCompHomologyFunctorIso`);
   - `gmEndCondensedModelIso`: `E_P⁻¹ ε_G^* E_{𝔾_m} ≅ ε_G^*ᵃ`, from
     `upperStarCondensedModInverseIso` and the unit of `E_{𝔾_m}`.

The pasting lemmas `pastingIso`, `twistCancelPasting`, `zeroExtensionPasting` and
`lisseHomologyPasting` are stated for arbitrary functors and natural isomorphisms between them
and are instantiated by term, which keeps the type checking of the concrete composites small.

The module imports `Langlands.Correspondence.Laumon.FourierEndFunctors`,
`Langlands.Correspondence.Laumon.PuncturedEndReflectionSquare`,
`Langlands.Correspondence.Laumon.ArithmeticTateTensorInverse`,
`Langlands.Correspondence.Laumon.CohomologySheafRestriction`,
`Langlands.Correspondence.Laumon.WeilTensorDegreeZero`, `Langlands.Sheaf.AdicModelTensorLeft`
and, from weil-conjectures, `WeilConjectures.TateTwist.Pullback`.
