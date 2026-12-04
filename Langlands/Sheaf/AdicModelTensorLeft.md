# The coequalizer tensor product of `ℓ`-adic sheaves in the condensed model

The module `Langlands.Sheaf.AdicModelTensorLeft`, namespace `AlgebraicGeometry.ProEtale`,
compares two tensor products of sheaves with `ℚ̄_ℓ` coefficients on a scheme `X`.

- On `ℓ`-adic sheaves (`AdicSheaf ℓ X` of weil-conjectures), the tensor product used for lisse
  sheaves, for instance by `fieldLisseTensor` (module
  `Langlands.Correspondence.Laumon.FieldMonodromyTwist`) and `localFourierReflectionTateFunctor`
  (module `Langlands.Correspondence.Laumon.LocalFourierInverse`), is the coequalizer tensor
  product `CategoryTheory.Mod.tensorLeft H` of module objects over a commutative monoid (weil-conjectures
  `WeilConjectures.CategoryTheory.Monoidal.Mod.Tensor`): `G ⊗_{ℚ̄_ℓ,X} H` is the coequalizer of
  the two actions `G ⊗ ℚ̄_ℓ ⊗ H ⇉ G ⊗ H`.
- On module objects over the condensed coefficient ring
  `Λ_X = condensedRingObj (Profinite.padicAlgClRingObj ℓ) X`, the tensor product used by the
  derived categories, pullbacks and Tate twists is the monoidal structure of `Mod_{Λ_X}`.

The two models are related by the equivalence
`E = adicSheafEquivCondensedMod ℓ X : AdicSheaf ℓ X ≌ Mod_{Λ_X}`.

## Contents

- `adicSheafEquivCondensedModInverseTensorLeftIso ℓ X T`: for a module object `T` over `Λ_X`,
  the natural isomorphism, in `M : Mod_{Λ_X}`,

  `E⁻¹(M) ⊗_{ℚ̄_ℓ,X} E⁻¹(T) ≅ E⁻¹(M ⊗ T)`,

  that is, `E.inverse ⋙ Mod.tensorLeft (E.inverse.obj T) ≅ tensorRight T ⋙ E.inverse`.

## Proof

It is the composite of two isomorphisms from weil-conjectures.

1. `CategoryTheory.Mod.relativeTensorRightIso` (module
   `WeilConjectures.CategoryTheory.ModuleObjects.RelativeTensorCoequalizer`) identifies the
   coequalizer tensor product `Mod.tensorLeft N` with the monoidal `tensorRight N` on module
   objects over a commutative monoid in a closed symmetric monoidal Grothendieck abelian
   category. It is applied in `AdicSheaf ℓ X`, with `N = E⁻¹(T)`.
2. `condensedModFunctorMonoidal ℓ X` (module
   `WeilConjectures.SixFunctors.ProEtale.Adic.AdicProjectionFormula`) makes `E.functor` strong
   monoidal, so `E.inverse` is strong monoidal (`Equivalence.inverseMonoidal`), and
   `Functor.Monoidal.commTensorRight` gives `E⁻¹(M) ⊗ E⁻¹(T) ≅ E⁻¹(M ⊗ T)` naturally in `M`.

The instance `IsCommMonObj` of the constant sheaf `ℚ̄_ℓ`, needed in step 1, comes from the
import `WeilConjectures.SixFunctors.ProEtale.Adic.Hom`. Like
`Langlands.Correspondence.Laumon.LisseTensorPowerDescent`, which also applies
`Mod.relativeTensorRightIso` to `ℓ`-adic sheaves, the file sets
`backward.isDefEq.respectTransparency false`.

The module imports `Langlands.MathlibBase` and, from weil-conjectures,
`WeilConjectures.CategoryTheory.ModuleObjects.RelativeTensorCoequalizer`,
`WeilConjectures.SixFunctors.ProEtale.Adic.AdicProjectionFormula` and
`WeilConjectures.SixFunctors.ProEtale.Adic.Hom`.
