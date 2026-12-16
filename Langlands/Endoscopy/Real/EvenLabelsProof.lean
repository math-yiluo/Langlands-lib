import Langlands.Endoscopy.Packet.EvenComparison
import Langlands.Endoscopy.Real.EvenLabelsStatement
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # Even orthogonal pairings as extensions of component characters -/

namespace Langlands.Endoscopy.Real

open Packet Multiplicative

universe u

/-- Rewriting the determinant kernel multiplicatively identifies the two restriction
fibres, preserving evaluations and twists by determinant characters. -/
theorem evenLabels : EvenLabelsStatement.{u} := by
  intro ι _ F hz
  obtain ⟨⟨L, hL⟩, hdet⟩ := evenComparison F hz
  -- The additive and multiplicative kernel conditions agree by definition.
  let k : Multiplicative (F.SOEven hz) ≃* (evenProjection F hz).ker :=
    L.toAddEquiv.toMultiplicative
  have hk (x : F.SOEven hz) : (k (ofAdd x)).val = ofAdd (F.evenMap hz x) :=
    congrArg ofAdd (hL x)
  refine ⟨hdet, k, hk, ?_⟩
  intro ξ
  let e : AddChar (F.OEven hz) ℂ ≃ (Multiplicative (F.OEven hz) →* ℂˣ) :=
    AddChar.toMonoidHomEquiv.trans MonoidHom.toHomUnitsMulEquiv.toEquiv
  let η := ξ.toMonoidHom.toHomUnits.comp k.symm.toMonoidHom
  have restrict (τ : AddChar (F.OEven hz) ℂ) :
      τ.compAddMonoidHom (F.evenMap hz).toAddMonoidHom = ξ ↔
        (e τ).comp (evenProjection F hz).ker.subtype = η := by
    -- Test the equality of unit-valued characters at k (ofAdd x).
    simp only [DFunLike.ext_iff]
    refine (ofAdd.trans k.toEquiv).forall_congr ?_
    intro x
    rw [Units.ext_iff]
    change τ (F.evenMap hz x) = ξ x ↔ ((e τ) (k (ofAdd x)).val : ℂ) =
      (ξ.toMonoidHom.toHomUnits (k.symm (k (ofAdd x))) : ℂ)
    rw [k.symm_apply_apply, hk]
    rfl
  let E : EvenLabel F hz ξ ≃ ComponentExtension (evenProjection F hz) η :=
    e.subtypeEquiv restrict
  refine ⟨E, fun _ _ => rfl, ?_⟩
  intro τ σ χ
  constructor
  · intro h x
    exact congrArg (fun ρ : ComponentExtension (evenProjection F hz) η =>
      (ρ.val (ofAdd x) : ℂ)) h.symm
  · intro h
    apply Subtype.ext
    apply MonoidHom.ext
    intro y
    exact Units.ext (h y.toAdd).symm

end Langlands.Endoscopy.Real
