import Langlands.Representation.Archimedean.RelativeCohomologyCharacter
import Langlands.Shimura.LevelRelativeCohomologyPresheaf

/-! # The inclusion of a coefficient character over all levels

See `LevelRelativeCohomologyCharacterInclusion.md`.
-/

noncomputable section

open CategoryTheory
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G K L V E Z : Type*}
  [Group G] [TopologicalSpace G] [Group K] [LieRing L] [LieAlgebra ℂ L] [Group Z]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G V}
  (σK : Representation ℂ K V) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hK : ∀ g k, σG g * σK k = σK k * σG g) (hL : ∀ g X, σG g * σL X = σL X * σG g)
  (P : HarishChandraPair K L)
  (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (z : Z →* K) (χ : Z →* ℂˣ)
  (hzK : ∀ a k, ξK (z a) * ξK k = ξK k * ξK (z a))
  (hzL : ∀ a X, ξK (z a) * ξL X = ξL X * ξK (z a))
  (q : ℕ)

local notation "ξKχ" => characterVectorsGroupAction (ξK.comp z) χ ξK hzK
local notation "ξLχ" => characterVectorsLieAction (ξK.comp z) χ ξL hzL

/-- Inclusion of the relative cohomology with the character subspace of the coefficient module
as a natural transformation on compact open levels. -/
def levelTensorCohomologyCharacterInclusion :
    levelTensorCohomologyPresheaf σK σL hK hL P ξKχ ξLχ q ⟶
      levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q where
  app U := ModuleCat.ofHom (P.tensorCohomologyCharacterMap ξK ξL z χ hzK hzL
    (ρ := fixedLevelGroupAction U.unop.subgroup σK hK)
    (π := fixedLevelLieAction U.unop.subgroup σL hL) q)
  naturality U U' a := by
    let g := fixedLevelTranslate σK σL hK hL a.unop.element a.unop.respects
    let inc₁ := tensorCharacterInclusion ξK ξL z χ hzK hzL
      (ρ := fixedLevelGroupAction U.unop.subgroup σK hK)
      (π := fixedLevelLieAction U.unop.subgroup σL hL)
    let inc₂ := tensorCharacterInclusion ξK ξL z χ hzK hzL
      (ρ := fixedLevelGroupAction U'.unop.subgroup σK hK)
      (π := fixedLevelLieAction U'.unop.subgroup σL hL)
    have h : coefficientIntertwinersComp (tensorRightCoefficientIntertwiners ξKχ ξLχ g) inc₂ =
        coefficientIntertwinersComp inc₁ (tensorRightCoefficientIntertwiners ξK ξL g) := by
      apply Subtype.ext
      apply TensorProduct.ext'
      intro v e
      show (characterVectors (ξK.comp z) χ).subtype.lTensor _
          (g.1.rTensor _ (v ⊗ₜ[ℂ] e)) =
        g.1.rTensor E ((characterVectors (ξK.comp z) χ).subtype.lTensor _ (v ⊗ₜ[ℂ] e))
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
    apply ModuleCat.hom_ext
    change (P.cohomologyMap inc₂ q).comp
        (P.cohomologyMap (tensorRightCoefficientIntertwiners ξKχ ξLχ g) q) =
      (P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL g) q).comp
        (P.cohomologyMap inc₁ q)
    rw [← cohomologyMap_comp, ← cohomologyMap_comp, h]

end Langlands.Shimura.LevelHecke
