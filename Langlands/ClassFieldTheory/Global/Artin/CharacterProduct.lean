import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtin
import Nyll.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility
import Langlands.Global.Adelic

/-! # Applying a character to the global Artin product -/

noncomputable section

namespace Langlands.ClassFieldTheory.Global.Artin

open GlobalClassFieldTheory.Reciprocity
open scoped IsMulCommutative

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
  {A : Type*} [CommMonoid A] (χ : Gal(L / K) →* A)

/-- Local geometric Artin factors of an idèle indexed by the Library's finite places. -/
def finiteFactors (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] (a : IdeleGroup K)
    (v : Langlands.Global.FinitePlace K) : Gal(L / K) :=
  chosenFinitePlaceArtinMonoidHom (L := L) v (IdeleGroup.finiteComponent v a)

/-- Local geometric Artin factors at the infinite places. -/
def infiniteFactors (L : Type*) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L] (a : IdeleGroup K)
    (v : Langlands.Global.InfinitePlace K) : Gal(L / K) :=
  chosenInfinitePlaceArtinMonoidHom (L := L) v (IdeleGroup.infiniteComponent v a)

theorem finiteFactors_support (a : IdeleGroup K) :
    (Function.mulSupport (finiteFactors L a)).Finite :=
  finitePlaceArtinFactors_hasFiniteMulSupport (L := L) a

theorem character_product (a : IdeleGroup K) :
    (∏ v, χ (infiniteFactors L a v)) * (∏ᶠ v, χ (finiteFactors L a v)) =
      χ (globalArtinMonoidHom (L := L) a) := by
  rw [← map_prod, ← χ.map_finprod (finiteFactors_support a), ← map_mul]
  exact congrArg χ (globalArtinMonoidHom_apply (L := L) a).symm

theorem character_product_principal (a : Kˣ) :
    (∏ v, χ (infiniteFactors L (IdeleGroup.principalIdele K a) v)) *
      (∏ᶠ v, χ (finiteFactors L (IdeleGroup.principalIdele K a) v)) = 1 := by
  rw [character_product, globalArtinMonoidHom_principalIdele, map_one]

end Langlands.ClassFieldTheory.Global.Artin
