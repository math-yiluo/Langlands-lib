import Langlands.MathlibBase
import WeilConjectures.CategoryTheory.ModuleObjects.RelativeTensorCoequalizer
import WeilConjectures.SixFunctors.ProEtale.Adic.AdicProjectionFormula
import WeilConjectures.SixFunctors.ProEtale.Adic.Hom

/-!
# The coequalizer tensor product of `ℓ`-adic sheaves in the condensed model

On `ℓ`-adic sheaves, the tensor product `G ↦ G ⊗_{ℚ̄_ℓ,X} H` used for lisse sheaves is the
coequalizer tensor product `CategoryTheory.Mod.tensorLeft H`. Under the equivalence
`E : AdicSheaf ℓ X ≌ Mod_{Λ_X}` of the two models (`adicSheafEquivCondensedMod`) it corresponds
to the monoidal tensor product of module objects over the condensed coefficient ring:
`E⁻¹(M) ⊗ E⁻¹(T) ≅ E⁻¹(M ⊗ T)`, naturally in `M`
(`adicSheafEquivCondensedModInverseTensorLeftIso`). The proof composes the identification of
the coequalizer tensor product with the monoidal one (`CategoryTheory.Mod.relativeTensorRightIso`)
with the strong monoidal structure of `E⁻¹` obtained from that of `E`
(`condensedModFunctorMonoidal`).
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

set_option backward.isDefEq.respectTransparency false

namespace AlgebraicGeometry.ProEtale

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u})

/-- **The coequalizer tensor product in the condensed model.** For a module object `T` over the
condensed coefficient ring on `X`, tensoring on the right with `T` in the condensed model and
then passing to `ℓ`-adic sheaves is the coequalizer tensor product with the `ℓ`-adic sheaf of
`T`: `E⁻¹(M) ⊗_{ℚ̄_ℓ,X} E⁻¹(T) ≅ E⁻¹(M ⊗ T)`, naturally in `M`. -/
def adicSheafEquivCondensedModInverseTensorLeftIso
    (T : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)) :
    (adicSheafEquivCondensedMod ℓ X).inverse ⋙
        Mod.tensorLeft ((adicSheafEquivCondensedMod ℓ X).inverse.obj T) ≅
      tensorRight T ⋙ (adicSheafEquivCondensedMod ℓ X).inverse :=
  letI := condensedModFunctorMonoidal ℓ X
  letI := (adicSheafEquivCondensedMod ℓ X).inverseMonoidal
  Functor.isoWhiskerLeft _ (Mod.relativeTensorRightIso _) ≪≫
    Functor.Monoidal.commTensorRight (adicSheafEquivCondensedMod ℓ X).inverse T

end AlgebraicGeometry.ProEtale
