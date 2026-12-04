# Functors between lisse sheaves on `𝔾_m`, the affine line and the punctured end traits

Module `Langlands.Correspondence.Laumon.FourierEndFunctors`, namespace
`Langlands.Henniart.Laumon`.

In Laumon (1987), (2.5.6), printed p. 169, let `F` be the canonical extension of a lisse sheaf
`V` on the punctured trait at `0` to `𝔾_m = A - {0}` and `M` the Fourier–Deligne transform of
the extension by zero `j_!F` to the affine line. The restriction of `M` to the punctured trait at
dual infinity gives the forward local transform `F^(0,∞')(V)`. The exchanged local transform
`F^(∞',0)` of that restriction is identified with the degree-zero vanishing cycles at the origin
of the second global transform, and global Fourier inversion (`a^*𝓕'𝓕(j_!F)(1) ≅ j_!F`) then
gives the composite with reflection and Tate twist. These identifications are natural in `V`.

The functors of this module package restriction, extension by zero and ordinary cohomology
sheaves for use in such comparisons. The Library defines these operations object by object: the
restriction `F.upperStar ℓ (puncturedEndToGm k e)`, the complex `lisseComplex ℓ U F`, the
extension by zero `zeroExtendedLisse k ℓ X U F` and the cohomology sheaf
`curveCohomologySheaf ℓ X K n` (modules `TameCovers` and `EulerPoincare`). This module makes them
functors, so that natural isomorphisms between composites of them and of the global Fourier
transform `boundedConstructibleArithmeticFourier` can be stated. `lineEndCohomologyFunctor` takes
an ordinary cohomology sheaf and restricts it to a punctured trait. Laumon's degree-zero
vanishing cycles at the origin are not an operation of this form in general. They are computed
by the restriction to the punctured trait when the stalk at the origin vanishes, as it does for
the second transform of `j_!F` by global inversion, since `j_!F` has zero stalk at `0`.

## Contents

- `gmEndRestrictionMap` and `gmEndRestriction k ℓ e`: the restriction functor from lisse sheaves
  on `𝔾_m` (`gmOpen k`) to lisse sheaves on the punctured end trait `puncturedEnd k e`, the
  pullback along `puncturedEndToGm k e` on objects and the pullback functor `adicUpperStar` on
  morphisms; `gmEndRestriction_obj` records its value on objects.
- `IsLocalFourierLisseLift.precomp`: if `F` lifts the local Fourier phase `φ` on the inputs `I`
  (`IsLocalFourierLisseLift ℓ ψ φ S I F`, module `LocalFourierInverse`), then for every functor
  `H : D ⥤ C`, `H ⋙ F` lifts `φ` on the inputs `H ⋙ I`.
- `lisseComplexFunctor ℓ U`: lisse sheaves on a quasi-compact quasi-separated scheme `U` as
  bounded constructible complexes concentrated in degree `0`. It is the composite of the
  inclusion of lisse sheaves into `ℓ`-adic sheaves, the equivalence with condensed modules
  `adicSheafEquivCondensedMod` and the inclusion `DerivedCategory.singleFunctor _ 0`, landing in
  the bounded constructible complexes; on objects it is `lisseComplex ℓ U`
  (`lisseComplexFunctor_obj`).
- `lineEndCohomologyFunctor k ℓ e n`: for `K` a bounded constructible complex on the affine line
  `(fourierLine k).left`, the pullback along `puncturedEndToLine k e` of its `n`-th cohomology
  sheaf `curveCohomologySheaf`, as a lisse sheaf on the punctured end trait
  (`lineEndCohomologyFunctor_obj`). The values are lisse by
  `isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField`: the punctured end trait is the
  spectrum of a field and the affine line is noetherian.
- `zeroExtensionFunctor k ℓ X U`: for a finite field `k` of characteristic different from `ℓ`, a
  separated quasi-compact `k`-scheme `X` locally of finite type and an open `U` of `X`, the
  extension by zero `F ↦ j_!F` of lisse sheaves on `U`, as bounded constructible complexes on
  `X`: `lisseComplexFunctor` followed by the lower-shriek functor
  `boundedConstructibleOpenImmersionLowerShriek` of the open immersion `openOverHom X U`. On
  objects it is `zeroExtendedLisse k ℓ X U` (`zeroExtensionFunctor_obj`).

The `_obj` lemmas hold by `rfl`.

## Provenance

The four functors are the functorial forms of constructions that the Library already makes
object by object. Laumon (1987), (2.5.6), printed p. 169, uses three of these operations as
functors of `V`: the restriction to the punctured trait, `j_!` (with Laumon's sheaves regarded as
complexes concentrated in degree `0`) and the restriction of the degree-zero cohomology sheaf of
the first global transform to the punctured trait at dual infinity. The exchanged step of (2.5.6)
uses vanishing cycles at the origin instead. These are computed by the restriction to the
punctured trait at `0` when the stalk at the origin vanishes, as described above. On morphisms
the functors use the functors
from which the objectwise definitions are built
(`adicUpperStar`, `adicSheafEquivCondensedMod`, `DerivedCategory.singleFunctor`,
`DerivedCategory.homologyFunctor`, `boundedConstructibleOpenImmersionLowerShriek`).
`IsLocalFourierLisseLift.precomp` is the observation that the identifications in the definition
of `IsLocalFourierLisseLift` may be restricted along any functor.

## Proof notes

`gmEndRestriction` preserves identities and composites because `adicUpperStar` does, checked
on the underlying `ℓ`-adic sheaves (`ObjectProperty.hom_ext`). `lisseComplexFunctor` and
`lineEndCohomologyFunctor` are lifts through full subcategories (`ObjectProperty.lift`) of
composites of functors, with the membership proofs `(lisseComplex ℓ U F).property` and
`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField`. The proof of
`IsLocalFourierLisseLift.precomp` restricts the family of identifications `θ` of the given lift to
the objects `H.obj X`, and its two conditions to these objects and the morphisms `H.map g`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), (2.5.6), printed p. 169.
