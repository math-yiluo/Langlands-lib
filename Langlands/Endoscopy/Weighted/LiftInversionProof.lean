import Langlands.Endoscopy.Weighted.LiftInversion

/-! # Inversion of the induced elliptic lifts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u
variable {T : Type u} [CommGroup T]

/-- The root test for the ordinary fixed centre is the same at `t` and `t⁻¹`. -/
theorem isOrdinaryCenter_inv (Φ : Set (T →* ℂˣ)) (U Z : Subgroup T) (t : T) :
    IsOrdinaryCenter Φ U Z t ↔ IsOrdinaryCenter Φ U Z t⁻¹ := by
  have key : ∀ α : T →* ℂˣ, α t⁻¹ = 1 ↔ α t = 1 := fun α => by rw [map_inv, inv_eq_one]
  simp only [IsOrdinaryCenter, key]

namespace LiftCoset
variable (C : LiftCoset T)

theorem uninvert_invert (q : C.Lift) : C.uninvert (C.invert q) = q :=
  Subtype.ext (inv_inv q.val)

theorem invert_uninvert (q : C.inverse.Lift) : C.invert (C.uninvert q) = q :=
  Subtype.ext (inv_inv q.val)

/-- Inversion of the quotient coordinate as an equivalence between the coset of
`s` and the coset of `s⁻¹`. -/
def invertEquiv : C.Lift ≃ C.inverse.Lift where
  toFun := C.invert
  invFun := C.uninvert
  left_inv := C.uninvert_invert
  right_inv := C.invert_uninvert

theorem invertEquiv_apply (q : C.Lift) : C.invertEquiv q = C.invert q := rfl

theorem invert_bijective : Function.Bijective C.invert :=
  C.invertEquiv.bijective

/-- Inversion sends the class of `s` to the class of `s⁻¹`. -/
theorem invert_base : C.invert C.base = C.inverse.base := rfl

end LiftCoset

namespace EndoscopicLifts
variable (D : EndoscopicLifts T)

/-- The induced centre of `D.inverse` at the inverted lift is the induced centre
of `D` at the original lift. -/
theorem inverse_induced_invert (q : D.toLiftCoset.Lift) :
    D.inverse.induced (D.toLiftCoset.invert q) = D.induced q := by
  show D.induced (D.toLiftCoset.uninvert (D.toLiftCoset.invert q)) = D.induced q
  rw [LiftCoset.uninvert_invert]

theorem inverse_induced_base :
    D.inverse.induced D.inverse.toLiftCoset.base = D.induced D.toLiftCoset.base :=
  D.inverse_induced_invert D.toLiftCoset.base

/-- Inversion of the quotient coordinate restricted to the elliptic lifts. -/
def invertElliptic : D.inducedElliptic ≃ D.inverse.inducedElliptic :=
  Equiv.subtypeEquiv (p := fun q => centerIndex D.G (D.induced q) ≠ 0)
    (q := fun q => centerIndex D.inverse.G (D.inverse.induced q) ≠ 0)
    D.toLiftCoset.invertEquiv fun q => by
      show _ ↔ centerIndex D.G (D.inverse.induced (D.toLiftCoset.invert q)) ≠ 0
      rw [inverse_induced_invert]

theorem invertElliptic_val (q : D.inducedElliptic) :
    (D.invertElliptic q).val = D.toLiftCoset.invert q.val := rfl

theorem ambientIndex_invertElliptic (q : D.inducedElliptic) :
    D.inverse.ambientIndex (D.invertElliptic q) = D.ambientIndex q := by
  show centerIndex D.G (D.inverse.induced (D.toLiftCoset.invert q.val)) =
    centerIndex D.G (D.induced q.val)
  rw [inverse_induced_invert]

theorem leviIndex_inverse : D.inverse.leviIndex = D.leviIndex := rfl

theorem coefficient_invertElliptic (q : D.inducedElliptic) :
    D.inverse.coefficient (D.invertElliptic q) = D.coefficient q := by
  unfold coefficient
  rw [ambientIndex_invertElliptic, leviIndex_inverse]

/-- The elliptic base of `D` corresponds to the elliptic base of `D.inverse`. -/
theorem invertElliptic_base (h : centerIndex D.G (D.induced D.toLiftCoset.base) ≠ 0) :
    ∃ h', D.invertElliptic (D.base h) = D.inverse.base h' :=
  ⟨by rw [inverse_induced_base]; exact h, Subtype.ext (LiftCoset.invert_base _)⟩

end EndoscopicLifts

/-- `LiftInversionStatement`: inversion of the dual parameter identifies the
induced elliptic lifts with their centres, indices and coefficients, and the
corresponding weighted sums. -/
theorem liftInversion : LiftInversionStatement.{u} := by
  intro T _
  refine ⟨isOrdinaryCenter_inv, fun D => ?_⟩
  intro E
  refine ⟨D.toLiftCoset.invert_bijective, D.toLiftCoset.invert_base, D.inverse_induced_invert,
    D.invertElliptic, fun q => ⟨rfl, D.ambientIndex_invertElliptic q,
      D.coefficient_invertElliptic q⟩, D.invertElliptic_base, ?_⟩
  intro _ _ S S' hS
  have hterm : ∀ q, (E.coefficient (D.invertElliptic q) : ℂ) * S' (D.invertElliptic q) =
      (D.coefficient q : ℂ) * S q := fun q => by
    rw [hS]
    exact congrArg (fun c : ℚ => (c : ℂ) * S q) (D.coefficient_invertElliptic q)
  have hsum : (∑ q, (D.coefficient q : ℂ) * S q) = ∑ q, (E.coefficient q : ℂ) * S' q :=
    Fintype.sum_equiv D.invertElliptic _ _ fun q => (hterm q).symm
  refine ⟨hsum, fun h h' => ?_⟩
  obtain ⟨h'', he⟩ := D.invertElliptic_base h
  classical
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_erase_eq_sub (Finset.mem_univ _),
    hsum, ← hterm (D.base h), he]

end Langlands.Endoscopy.Weighted
