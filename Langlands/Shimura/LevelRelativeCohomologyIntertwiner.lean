import Langlands.Shimura.LevelRelativeCohomologyPresheaf

/-! # Maps of level relative cohomology induced by intertwiners

Let `W` and `V` carry commuting actions of a group `G` and of a pair `(𝔤, K)`, and let
`f : W → V` be a linear map intertwining all three actions. For a subgroup `U` of `G`, `f` maps
the `U`-fixed vectors of `W` to those of `V` (`fixedLevelIntertwiner`), and so induces a map
`H^q(𝔤, K; W^U ⊗ E) → H^q(𝔤, K; V^U ⊗ E)` on relative cohomology
(`fixedLevelIntertwinerCohomology`). These maps commute with translation by elements of `G`
(`fixedLevelIntertwinerCohomology_translate`), so they form a morphism of presheaves on compact
open levels `levelTensorCohomologyPresheafMap`, an isomorphism when every component is bijective
(`isIso_levelTensorCohomologyPresheafMap_app`). -/

noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe uG uK uL uW uE

variable {G : Type uG} {K : Type uK} {L : Type uL} {W : Type uW} {V : Type uW} {E : Type uE}
  [Group G] [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G W} (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g) (hL : ∀ g x, σG g * σL x = σL x * σG g)
  {τG : Representation ℂ G V} (τK : Representation ℂ K V) (τL : L →ₗ⁅ℂ⁆ Module.End ℂ V)
  (h'K : ∀ g k, τG g * τK k = τK k * τG g) (h'L : ∀ g x, τG g * τL x = τL x * τG g)
  (f : W →ₗ[ℂ] V) (hfG : ∀ g w, f (σG g w) = τG g (f w))
  (hfK : ∀ k w, f (σK k w) = τK k (f w)) (hfL : ∀ x w, f (σL x w) = τL x (f w))

omit [Group K] [LieRing L] [LieAlgebra ℂ L] in
include hfG in
/-- A `G`-intertwiner maps `U`-fixed vectors to `U`-fixed vectors. -/
theorem map_mem_fixedVectors (U : Subgroup G) (v : fixedVectors σG U) :
    f v.1 ∈ fixedVectors τG U := fun u => by
  change τG (u : G) (f v.1) = f v.1
  rw [← hfG]
  exact congrArg f (v.2 u)

/-- The restriction of `f` to the `U`-fixed vectors, as an intertwiner of the induced
`(𝔤, K)`-actions. -/
def fixedLevelIntertwiner (U : Subgroup G) :
    coefficientIntertwiners (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
      (fixedLevelGroupAction U τK h'K) (fixedLevelLieAction U τL h'L) :=
  ⟨(f.comp (fixedVectors σG U).subtype).codRestrict (fixedVectors τG U)
      (map_mem_fixedVectors f hfG U),
    mem_coefficientIntertwiners.mpr
      ⟨fun k v => Subtype.ext (by
          change f (σK k v.1) = τK k (f v.1)
          exact hfK k v.1),
        fun x v => Subtype.ext (by
          change f (σL x v.1) = τL x (f v.1)
          exact hfL x v.1)⟩⟩

@[simp] theorem fixedLevelIntertwiner_apply_coe (U : Subgroup G) (v : fixedVectors σG U) :
    ((fixedLevelIntertwiner σK σL hK hL τK τL h'K h'L f hfG hfK hfL U).1 v : V) = f v.1 :=
  rfl

variable (P : HarishChandraPair K L) (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (q : ℕ)

/-- The map `H^q(𝔤, K; W^U ⊗ E) → H^q(𝔤, K; V^U ⊗ E)` induced by `f`. -/
abbrev fixedLevelIntertwinerCohomology (U : Subgroup G) :=
  P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL
    (fixedLevelIntertwiner σK σL hK hL τK τL h'K h'L f hfG hfK hfL U)) q

local notation "Φ" => fixedLevelIntertwiner σK σL hK hL τK τL h'K h'L f hfG hfK hfL

/-- The maps induced by `f` commute with translation by an element `g` of `G`. -/
theorem fixedLevelIntertwinerCohomology_translate {U U' : Subgroup G} (g : G)
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    (fixedLevelIntertwinerCohomology σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q U').comp
        (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g hg) =
      (fixedLevelTranslateCohomology τK τL h'K h'L P ξK ξL q g hg).comp
        (fixedLevelIntertwinerCohomology σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q U) := by
  have h : coefficientIntertwinersComp
      (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate σK σL hK hL g hg))
      (tensorRightCoefficientIntertwiners ξK ξL (Φ U')) =
      coefficientIntertwinersComp (tensorRightCoefficientIntertwiners ξK ξL (Φ U))
        (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate τK τL h'K h'L g hg)) := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v e
    change (((Φ U').1 ((fixedLevelTranslate σK σL hK hL g hg).1 v)) ⊗ₜ e : _) =
      ((fixedLevelTranslate τK τL h'K h'L g hg).1 ((Φ U).1 v)) ⊗ₜ e
    congr 1
    apply Subtype.ext
    exact hfG g v.1
  rw [← cohomologyMap_comp, ← cohomologyMap_comp, h]

variable [TopologicalSpace G]

/-- **The morphism of level presheaves induced by an intertwiner**: the maps
`H^q(𝔤, K; W^U ⊗ E) → H^q(𝔤, K; V^U ⊗ E)` induced by `f`, natural in the compact open level
`U`. -/
def levelTensorCohomologyPresheafMap :
    levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q ⟶
      levelTensorCohomologyPresheaf τK τL h'K h'L P ξK ξL q where
  app U := ModuleCat.ofHom
    (fixedLevelIntertwinerCohomology σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q
      U.unop.subgroup)
  naturality _ _ a := ModuleCat.hom_ext
    (fixedLevelIntertwinerCohomology_translate σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q
      a.unop.element a.unop.respects)

@[simp] theorem levelTensorCohomologyPresheafMap_app_hom (U : (CompactOpenLevel G)ᵒᵖ) :
    ((levelTensorCohomologyPresheafMap σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q).app
        U).hom =
      fixedLevelIntertwinerCohomology σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q
        U.unop.subgroup :=
  rfl

/-- A component of the morphism induced by `f` is an isomorphism when the induced map on
relative cohomology is bijective. -/
theorem isIso_levelTensorCohomologyPresheafMap_app (U : (CompactOpenLevel G)ᵒᵖ)
    (hU : Function.Bijective
      (fixedLevelIntertwinerCohomology σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL q
        U.unop.subgroup)) :
    IsIso ((levelTensorCohomologyPresheafMap σK σL hK hL τK τL h'K h'L f hfG hfK hfL P ξK ξL
      q).app U) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr hU

end Langlands.Shimura.LevelHecke
