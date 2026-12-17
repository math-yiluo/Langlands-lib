import Langlands.Endoscopy.Weighted.EndoscopicLifts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Complex.Basic

/-! # Inverting ordinary endoscopic parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open scoped Classical

universe u
variable {T : Type u} [CommGroup T]

/-- Invert the chosen parameter in the same dual torus. -/
def LiftCoset.inverse (C : LiftCoset T) : LiftCoset T :=
  { C with s := C.s⁻¹ }

/-- Inversion on the whole quotient coset, before imposing ellipticity. -/
def LiftCoset.invert (C : LiftCoset T) (q : C.Lift) : C.inverse.Lift :=
  ⟨q.val⁻¹, by
    obtain ⟨z, hz⟩ := q.property
    refine ⟨z⁻¹, ?_⟩
    change QuotientGroup.mk (C.s⁻¹ * z.val⁻¹) = q.val⁻¹
    rw [← hz, ← mul_inv]
    rfl⟩

/-- Return from the inverse coset by inverting the quotient coordinate. -/
def LiftCoset.uninvert (C : LiftCoset T) (q : C.inverse.Lift) : C.Lift :=
  ⟨q.val⁻¹, by
    obtain ⟨z, hz⟩ := q.property
    refine ⟨z⁻¹, ?_⟩
    change QuotientGroup.mk (C.s * z.val⁻¹) = q.val⁻¹
    change QuotientGroup.mk (C.s⁻¹ * z.val) = q.val at hz
    rw [← hz]
    exact congrArg (QuotientGroup.mk (s := C.fixedG))
      (show C.s * z.val⁻¹ = (C.s⁻¹ * z.val)⁻¹ by rw [mul_inv, inv_inv])⟩

/-- Keep the endoscopic actions and transport the induced centres by inversion. -/
def EndoscopicLifts.inverse (D : EndoscopicLifts T) : EndoscopicLifts T where
  toLiftCoset := D.toLiftCoset.inverse
  G := D.G
  M := D.M
  G_le_M := D.G_le_M
  fixedG_le := D.fixedG_le
  fixedM_le := D.fixedM_le
  M' := D.M'
  levi_elliptic := D.levi_elliptic
  induced q := D.induced (D.toLiftCoset.uninvert q)

/-- Fixed centre in the ordinary dual root model. `U` is the fixed subgroup
of the torus for the chosen action and `Φ` consists of dual roots. -/
def IsOrdinaryCenter (Φ : Set (T →* ℂˣ)) (U Z : Subgroup T) (t : T) : Prop :=
  ∀ a, a ∈ Z ↔ a ∈ U ∧ ∀ α ∈ Φ, α t = 1 → α a = 1

/-- Inversion preserves the root test for the fixed centre, identifies
the two elliptic lift sets with their indices and transports both the full
sum and the sum with the distinguished term removed. -/
def LiftInversionStatement : Prop :=
  ∀ (T : Type u) [CommGroup T],
    (∀ (Φ : Set (T →* ℂˣ)) (U Z : Subgroup T) (t : T),
      IsOrdinaryCenter Φ U Z t ↔ IsOrdinaryCenter Φ U Z t⁻¹) ∧
    ∀ D : EndoscopicLifts T,
      let E := D.inverse
      Function.Bijective D.toLiftCoset.invert ∧
      D.toLiftCoset.invert D.toLiftCoset.base = E.toLiftCoset.base ∧
      (∀ q, E.induced (D.toLiftCoset.invert q) = D.induced q) ∧
      ∃ e : D.inducedElliptic ≃ E.inducedElliptic,
        (∀ q, (e q).val = D.toLiftCoset.invert q.val ∧
          E.ambientIndex (e q) = D.ambientIndex q ∧ E.coefficient (e q) = D.coefficient q) ∧
        (∀ h, ∃ h', e (D.base h) = E.base h') ∧
        ∀ [Fintype D.inducedElliptic] [Fintype E.inducedElliptic]
          (S : D.inducedElliptic → ℂ) (S' : E.inducedElliptic → ℂ),
          (∀ q, S' (e q) = S q) →
          (∑ q, (D.coefficient q : ℂ) * S q) = (∑ q, (E.coefficient q : ℂ) * S' q) ∧
          ∀ h h', (∑ q ∈ Finset.univ.erase (D.base h), (D.coefficient q : ℂ) * S q) =
            ∑ q ∈ Finset.univ.erase (E.base h'), (E.coefficient q : ℂ) * S' q

end Langlands.Endoscopy.Weighted
