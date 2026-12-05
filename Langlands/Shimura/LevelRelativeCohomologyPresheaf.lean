import Langlands.Shimura.PEL.HarrisTaylorCMNaturalRelativeComparison
import Mathlib.Algebra.DirectSum.Module

/-! # Relative cohomology of fixed vectors as a presheaf on compact open levels

Let `σG` be a representation of a group `G` on `W` commuting with an action `(σK, σL)` of a
Harish-Chandra pair `(𝔤, K)`, and let `(ξK, ξL)` be an action of the pair on `E`. For a compact
open level `U` of `G` the `U`-fixed vectors `W^U` carry the restricted actions, and
`levelTensorCohomologyPresheaf` sends `U` to `H^q(𝔤, K; W^U ⊗ E)`. An arrow `U' ⟶ U` with
element `g` (so `g⁻¹ U' g ⊆ U`) acts through `σG g : W^U → W^{U'}`
(`LevelHecke.fixedLevelTranslateCohomology`). `directSumPresheaf` is the pointwise direct sum of
a family of presheaves of modules. See `LevelRelativeCohomologyPresheaf.md`.
-/

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe uG uK uL uW uE

variable {G : Type uG} {K : Type uK} {L : Type uL} {W : Type uW} {E : Type uE}
  [Group G] [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G W} (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g) (hL : ∀ g x, σG g * σL x = σL x * σG g)
  (P : HarishChandraPair K L) (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (q : ℕ)

/-- Translation by the identity is the identity on the relative cohomology of `U`-fixed
vectors. -/
theorem fixedLevelTranslateCohomology_one {U : Subgroup G}
    (h1 : ∀ u ∈ U, (1 : G)⁻¹ * u * 1 ∈ U) :
    fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q 1 h1 = LinearMap.id := by
  have h : tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate σK σL hK hL 1 h1) =
      coefficientIntertwinersId _ _ := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v e
    change (((fixedLevelTranslate σK σL hK hL 1 h1).1 v) ⊗ₜ e : _) = v ⊗ₜ e
    congr 1
    apply Subtype.ext
    simp
  rw [fixedLevelTranslateCohomology, h, cohomologyMap_id]

/-- Translation by `g' * g` is translation by `g` followed by translation by `g'`. -/
theorem fixedLevelTranslateCohomology_mul (g g' : G) {U U' U'' : Subgroup G}
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) (hg' : ∀ u ∈ U'', g'⁻¹ * u * g' ∈ U')
    (hgg' : ∀ u ∈ U'', (g' * g)⁻¹ * u * (g' * g) ∈ U) :
    fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q (g' * g) hgg' =
      (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g' hg').comp
        (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g hg) := by
  have h : tensorRightCoefficientIntertwiners ξK ξL
      (fixedLevelTranslate σK σL hK hL (g' * g) hgg') =
      coefficientIntertwinersComp
        (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate σK σL hK hL g hg))
        (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate σK σL hK hL g' hg')) := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v e
    change (((fixedLevelTranslate σK σL hK hL (g' * g) hgg').1 v) ⊗ₜ e : _) =
      ((fixedLevelTranslate σK σL hK hL g' hg').1 ((fixedLevelTranslate σK σL hK hL g hg).1 v))
        ⊗ₜ e
    congr 1
    apply Subtype.ext
    simp only [fixedLevelTranslate_apply_coe, map_mul, Module.End.mul_apply]
  rw [fixedLevelTranslateCohomology, h, cohomologyMap_comp]

variable [TopologicalSpace G]

/-- The relative cohomology `H^q(𝔤, K; W^U ⊗ E)` of the `U`-fixed vectors, as a module. -/
abbrev levelTensorCohomology (U : CompactOpenLevel G) : ModuleCat.{max uL uW uE} ℂ :=
  ModuleCat.of ℂ (P.tensorCohomology (fixedLevelGroupAction U.subgroup σK hK)
    (fixedLevelLieAction U.subgroup σL hL) ξK ξL q)

/-- **Relative cohomology of fixed vectors over levels.** The presheaf on compact open levels
`U ↦ H^q(𝔤, K; W^U ⊗ E)`, where an arrow `U' ⟶ U` with element `g` (so `g⁻¹ U' g ⊆ U`) acts
through `σG g : W^U → W^{U'}` on the fixed vectors. -/
def levelTensorCohomologyPresheaf :
    (CompactOpenLevel G)ᵒᵖ ⥤ ModuleCat.{max uL uW uE} ℂ where
  obj U := levelTensorCohomology σK σL hK hL P ξK ξL q U.unop
  map a := ModuleCat.ofHom (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q
    a.unop.element a.unop.respects)
  map_id U := ModuleCat.hom_ext
    (fixedLevelTranslateCohomology_one σK σL hK hL P ξK ξL q
      (CompactOpenLevel.Arrow.respects (𝟙 U.unop)))
  map_comp a b := ModuleCat.hom_ext
    (fixedLevelTranslateCohomology_mul σK σL hK hL P ξK ξL q a.unop.element b.unop.element
      a.unop.respects b.unop.respects (a ≫ b).unop.respects)

@[simp] theorem levelTensorCohomologyPresheaf_map_hom {U U' : (CompactOpenLevel G)ᵒᵖ}
    (a : U ⟶ U') :
    ((levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q).map a).hom =
      fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q a.unop.element a.unop.respects :=
  rfl

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura

universe uC vC uI uM

/-- The pointwise direct sum `X ↦ ⨁ i, F_i(X)` of a family of functors to modules. -/
def directSumPresheaf {C : Type uC} [Category.{vC} C] {ι : Type uI}
    (F : ι → C ⥤ ModuleCat.{uM} ℂ) : C ⥤ ModuleCat.{max uI uM} ℂ where
  obj X := ModuleCat.of ℂ (⨁ i, (F i).obj X)
  map f := ModuleCat.ofHom (DirectSum.lmap fun i => ((F i).map f).hom)
  map_id X := by
    classical
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp
  map_comp f g := by
    classical
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    simp

@[simp] theorem directSumPresheaf_map_hom {C : Type uC} [Category.{vC} C] {ι : Type uI}
    (F : ι → C ⥤ ModuleCat.{uM} ℂ) {X Y : C} (f : X ⟶ Y) :
    ((directSumPresheaf F).map f).hom = DirectSum.lmap fun i => ((F i).map f).hom :=
  rfl

end Langlands.Shimura
