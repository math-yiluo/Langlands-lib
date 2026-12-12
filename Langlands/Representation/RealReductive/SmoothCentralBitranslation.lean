import Langlands.Representation.RealReductive.CoefficientCentralAnnihilator
import Langlands.Representation.RealReductive.SmoothScalarRightAction

/-! # Central differential operators commute with smooth bitranslation -/

noncomputable section

set_option autoImplicit false

open UniversalEnvelopingAlgebra
open scoped TensorProduct

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

open private translatedSpace translateEquiv translatedLieAction lift_translatedLieAction
  translatedLieAction_deriv from Langlands.Representation.RealReductive.CoefficientCentralAnnihilator

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local instance smoothBitranslationNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance smoothBitranslationNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance smoothBitranslationExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "S" => R.smoothScalarFunctions
local notation "D" => R.smoothScalarRightEnveloping

/-- Pullback of a smooth scalar function by left and right multiplication. -/
def smoothScalarBiTranslate (a b : G) : Module.End ℂ S where
  toFun f := ⟨biTranslate a b (f : G → ℂ), contMDiff_biTranslate a b f.property⟩
  map_add' f g := Subtype.ext (map_add _ (f : G → ℂ) (g : G → ℂ))
  map_smul' c f := Subtype.ext (map_smul _ c (f : G → ℂ))

@[simp]
theorem smoothScalarBiTranslate_apply (a b : G) (f : S) (g : G) :
    (R.smoothScalarBiTranslate a b f : G → ℂ) g = (f : G → ℂ) (a * g * b) := rfl

/-- Central differential equations on smooth functions are preserved by both
translations when the real group is of inner type. -/
def SmoothCentralBitranslationStatement : Prop :=
  R.IsInnerType → ∀ (a b : G) (z : R.envelopingCenter) (f : S),
    D z.val (R.smoothScalarBiTranslate a b f) = R.smoothScalarBiTranslate a b (D z.val f)

set_option maxHeartbeats 600000 in
theorem smoothCentralBitranslation : SmoothCentralBitranslationStatement R := by
  intro hR a b z f
  let e := translateEquiv (V := S) a b
  let d := R.smoothScalarRightLieAction
  let d' := translatedLieAction d a b
  have he : translatedSpace (V := S) a b ≤ S := by
    rintro _ ⟨f, hf, rfl⟩
    exact contMDiff_biTranslate a b hf
  have hd (X : R.lieAlgebra) (w : S) (g : G) :
      (d ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g =
        deriv (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • X))) 0 := by
    change (R.smoothScalarRightLieAction ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g = _
    rw [R.smoothScalarRightLieAction_real]
    exact (R.hasDerivAt_smoothScalarRightDerivative X w g).deriv.symm
  have h := (R.smoothScalarRightEnveloping_inclusion he d'
    (translatedLieAction_deriv d a b hd) z.val (e f)).symm
  change D z.val (R.smoothScalarBiTranslate a b f) =
    Submodule.inclusion he (lift ℂ (translatedLieAction d a b) z.val (e f)) at h
  rw [h, lift_translatedLieAction]
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    innerTypeEnvelopingCenter 𝔸 G R hR b⁻¹ z z.property]
  apply Subtype.ext
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe]
  change ((e ((lift ℂ d) z.val (e.symm (e f))) :
    translatedSpace (V := S) a b) : G → ℂ) = _
  rw [e.symm_apply_apply]
  rfl

end Langlands.RealReductive.RealReductiveGroup
