import Mathlib.Algebra.Group.Hom.Instances
import Langlands.Endoscopy.Real.OuterCosetStatement
import Langlands.Topology.ComplexCharacterExtension

/-! # Extension of component characters and uniqueness of the twist -/

namespace Langlands.Endoscopy.Real

universe uC uA

/-- The kernel character extends, and the characters of the quotient act simply
transitively on the extensions by pullback and multiplication. -/
theorem componentCharacterExtension : ComponentCharacterExtensionStatement.{uC, uA} := by
  intro C _ _ A _ q hq _ η
  constructor
  · obtain ⟨ρ, hρ⟩ := Langlands.Topology.exists_complex_character_extension
      q.ker.subtype Subtype.val_injective η
    exact ⟨⟨ρ, hρ⟩⟩
  intro ρ σ
  have hker : q.ker ≤ (σ.val / ρ.val).ker := by
    intro x hx
    change σ.val x / ρ.val x = 1
    exact div_eq_one.mpr (DFunLike.congr_fun (σ.property.trans ρ.property.symm) ⟨x, hx⟩)
  let ratio : {r : C →* ℂˣ // q.ker ≤ r.ker} := ⟨σ.val / ρ.val, hker⟩
  let descend := q.liftOfSurjective (G₃ := ℂˣ) hq
  have twist_iff (χ : A →* ℂˣ) : ρ.twist χ = σ ↔ descend.symm χ = ratio := by
    have hdiv : χ.comp q = σ.val / ρ.val ↔ χ.comp q * ρ.val = σ.val :=
      eq_div_iff_mul_eq' (a := χ.comp q) (b := σ.val) (c := ρ.val)
    exact ⟨fun h => Subtype.ext (hdiv.mpr (congrArg Subtype.val h)),
      fun h => Subtype.ext (hdiv.mp (congrArg Subtype.val h))⟩
  refine ⟨descend ratio, (twist_iff _).mpr (descend.symm_apply_apply ratio), ?_⟩
  intro χ hχ
  exact descend.symm.injective (((twist_iff χ).mp hχ).trans (descend.symm_apply_apply ratio).symm)

end Langlands.Endoscopy.Real
