# The local Fourier input of a tensor product with a pulled-back lisse sheaf

Module `Langlands.Correspondence.Laumon.LocalFourierInputTwist`.

Fix a prime `ℓ`, write `Λ` for the condensed coefficient ring `Profinite.padicAlgClRingObj ℓ`
of `ℚ̄_ℓ`, and let `η = puncturedEnd k .zero` be the punctured origin trait of a field `k`.
The local Fourier input of an arithmetic lisse sheaf `V` on `η` is
`localFourierInput ℓ V` (module `LocalFourier`): the module object of `V` over `Λ_η`, placed
in degree zero of the derived category. Two operations combine `V` with a lisse sheaf `G` on
`Spec k`:

- the lisse tensor product `fieldLisseTensor ℓ V (G.upperStar ℓ (puncturedEndToBase k .zero))`
  (module `FieldMonodromyTwist`) of `V` with the pullback of `G` along
  `puncturedEndToBase k .zero : η ⟶ Spec k` (module `UnramifiedLines`), taken among `ℓ`-adic
  sheaves and then placed in degree zero;
- the derived tensor product, in the derived category of module objects over `Λ_η`, of
  `localFourierInput ℓ V` with the derived pullback along `puncturedEndToBase k .zero` of the
  degree-zero complex `lisseComplex ℓ (Spec k) G` (module `EulerPoincare`).

The second is the input of the base-line comparison `LocalFourierBaseLineTensorStatement`
(module `LocalFourierBaseChange`), with `G` the unramified line of a character; the first is
the input of `LocalFourierUnramifiedTwistStatement`. This file shows that the two agree.

## Definitions

- `singleTensorSingleIsoOfLocallyFree ℓ N P hP`: for module objects `N`, `P` over `Λ_X` on a
  scheme `X` with `P` locally free, an isomorphism `N[0] ⊗ᴸ P[0] ≅ (N ⊗ P)[0]` in the derived
  category. A locally free module object is flat, so `P[0]` is K-flat
  (`CochainComplex.kFlat_single_obj_iff_flat`) and the derived tensor product is computed by
  the tensor product of complexes (`DerivedCategory.QObjTensorQObjIsoOfKFlatRight`). The tensor
  product of two complexes concentrated in degree zero is the tensor product of their terms in
  degree zero (`CochainComplex.map₂HomologicalComplexFlipObjSingleIso` followed by
  `HomologicalComplex.singleMapHomologicalComplex`).
- `leftDerivedUpperStarSingleIso ℓ f M`: for a morphism of schemes `f : X ⟶ Y` and a module
  object `M` over `Λ_Y`, an isomorphism `Lf^*(M[0]) ≅ (f^*M)[0]`. The pullback of module objects
  is exact, so its left derived functor is the functor induced on derived categories
  (`leftDerivedUpperStarIsoMapDerivedCategory`), and that functor commutes with placing in degree
  zero (`Functor.mapDerivedCategorySingleFunctor`).
- `localFourierInputTensorIso ℓ V G`: for `V : LocalFourierEndLisse k ℓ .zero` and a lisse sheaf
  `G` on `Spec k`, the isomorphism

  `localFourierInput ℓ (fieldLisseTensor ℓ V (G.upperStar ℓ (puncturedEndToBase k .zero))) ≅`
  `localFourierInput ℓ V ⊗ L(puncturedEndToBase k .zero)^*(lisseComplex ℓ (Spec k) G)`.

  It is the composite of four isomorphisms:
  1. the condensed model of the tensor product of `ℓ`-adic sheaves is the tensor product of the
     condensed models (`condensedRelativeTensorIso`), placed in degree zero;
  2. `singleTensorSingleIsoOfLocallyFree`, inverted, applied with the condensed model of the
     pulled-back sheaf `G.upperStar ℓ (puncturedEndToBase k .zero)`, which is locally free
     because that sheaf is lisse (`IsAdicLisseSheaf.isLocallyFree`);
  3. on the second factor, the condensed model of the pullback of `G` is the pullback of the
     condensed model of `G` (`adicUpperStarCompCondensedModIso`);
  4. on the second factor, `leftDerivedUpperStarSingleIso`, inverted.

No hypothesis on `k` beyond being a field is needed.

## Provenance

These are comparison isomorphisms internal to the Library's model of `ℓ`-adic sheaves as
module objects over `Λ`. Mathematically they express two standard facts: the derived tensor
product with a locally free sheaf placed in degree zero is the ordinary tensor product, and
the derived pullback of a sheaf placed in degree zero is its ordinary pullback.
