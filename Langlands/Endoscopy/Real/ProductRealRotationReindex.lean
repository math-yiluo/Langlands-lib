import Langlands.Endoscopy.Real.ProductRealRotationPresentation
import Langlands.Endoscopy.Real.ProductRealRotationDeterminant

/-! # Centralizer signs indexed by absolute weight -/

noncomputable section
set_option autoImplicit false
open Matrix
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open Weil.Archimedean TorusCocycle SignBlock CM
open private scale_axis from Langlands.Endoscopy.Real.ProductRealRotationParameter

variable {s : Shape} {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ}
  {f : EllipticLift m χ} {hn : s.NO = 2 * (m + 1)} {hf : IsEllipticLift f}
  {e d : Index s → ℤ} {k : s.I → ℕ} {C : Chamber s k} {a b : Move s}
  {x : RealSum} {D : RealData s}

/-- Keep the flips of a placement and put the absolute weights back in chamber order. -/
def unpermuted (a : Move s) : Move s := (Equiv.refl _,a.2)

theorem OrientedSpectrum.unpermuted (ha : OrientedSpectrum φ (C.exponent a))
    (h : MatchesOrthogonal x φ) (hx : Discrete D x k) :
    OrientedSpectrum φ (C.exponent (unpermuted a)) :=
  (ha.iff_parity h hx _).mpr (.inl rfl)

theorem Chamber.natAbs_unpermuted (C : Chamber s k) (a : Move s) :
    Int.natAbs ∘ C.exponent (unpermuted a) = C.weight := C.natAbs_exponent _

theorem pushSigns_unpermuted (hn : s.NO = 2 * (m + 1)) (a : Move s) (u : PairSigns m) :
    pushSigns hn (unpermuted a) u = u :=
  (chamberSigns_comp_iff hn _ _ _).mp rfl

namespace SignBlock

/-- An intertwiner may mix two axes only when their signed weights agree. -/
theorem intertwiner_weight {A : PlaneMatrix (Index s)}
    (h : ∀ w, weilAction (ofWeights d).corrected w * A = A * weilAction (ofWeights e).corrected w)
    {i j : Signed s} (hij : A i j ≠ 0) : axisWeight d i = axisWeight e j := by
  apply zpow_separate
  intro z
  obtain ⟨v,rfl⟩ := CircleCocycle.ratio_surjective z
  have hv := h (RealWeil.ofComplex v)
  rw [weilAction_complex, weilAction_complex, axisDiagonal, axisDiagonal] at hv
  have ht := congrArg (fun B : PlaneMatrix (Index s) => B i j) hv
  simp only [diagonal_mul, mul_diagonal, scale_axis] at ht
  rw [mul_comm (A i j)] at ht
  exact Circle.ext (mul_right_cancel₀ hij ht)

private theorem abs_axis (e : Index s → ℤ) (i : Signed s) :
    (axisWeight e i).natAbs = (Int.natAbs ∘ e) i.1 := by
  cases h : i.2 <;> simp [axisWeight,h]

/-- Signs constant on equal absolute weights are intertwined by the same matrix. -/
theorem intertwiner_signs {A : PlaneMatrix (Index s)}
    (h : ∀ w, weilAction (ofWeights d).corrected w * A = A * weilAction (ofWeights e).corrected w)
    {u v : Index s → ℤˣ} (hs : ∀ i j, (Int.natAbs ∘ d) i = (Int.natAbs ∘ e) j → u i = v j) :
    signElement u * A = A * signElement v := by
  ext i j
  rw [signElement, signElement, diagonal_mul, mul_diagonal]
  by_cases hij : A i j = 0
  · rw [hij,mul_zero,zero_mul]
  have hw := congrArg Int.natAbs (intertwiner_weight h hij)
  rw [abs_axis, abs_axis] at hw
  rw [hs _ _ hw, mul_comm]

namespace Presentation

theorem matrix_transport (S : Presentation hn hf φ e) (w : RealWeil) :
    dualMatrix hn S.g * fullMatrix hn (φ.toFull w) =
      weilAction (ofWeights e).corrected w * dualMatrix hn S.g := by
  have h := congrArg (lMatrix hn χ) (S.transport w)
  rw [map_mul, map_mul, lMatrix_inl] at h
  rw [← fullMatrix_composed hn hf]
  exact h

theorem reindex (S : Presentation hn hf φ e) (T : Presentation hn hf φ d)
    {u v : PairSigns m} (hs : ∀ i j, (Int.natAbs ∘ d) i = (Int.natAbs ∘ e) j →
      chamberSigns hn u i = chamberSigns hn v j) : T.E u = S.E v := by
  have h (w) : weilAction (ofWeights d).corrected w * dualMatrix hn (T.g * S.g⁻¹) =
      dualMatrix hn (T.g * S.g⁻¹) * weilAction (ofWeights e).corrected w := by
    apply ((Group.isUnit S.g).map (dualMatrix hn)).mul_right_cancel
    rw [mul_assoc, ← map_mul, inv_mul_cancel_right, mul_assoc, ← S.matrix_transport,
      ← mul_assoc, ← map_mul, inv_mul_cancel_right, T.matrix_transport]
  have he := intertwiner_signs h hs
  rw [← dualMatrix_signs hn hf, ← dualMatrix_signs hn hf, ← map_mul, ← map_mul] at he
  have hd : dualSigns hf u * (T.g * S.g⁻¹) = T.g * S.g⁻¹ * dualSigns hf v :=
    Subtype.ext (fullMatrix_injective hn he)
  apply Subtype.ext
  rw [S.signs, T.signs]
  calc
    _ = T.g⁻¹ * (dualSigns hf u * (T.g * S.g⁻¹)) * S.g := by group
    _ = _ := by rw [hd]; group

/-- Reading the signs in increasing absolute weight order removes the placement dependence. -/
theorem reindex_move (S : Presentation hn hf φ (C.exponent a))
    (T : Presentation hn hf φ (C.exponent b)) (u : PairSigns m) :
    T.E (pushSigns hn b u) = S.E (pushSigns hn a u) := by
  apply S.reindex T
  intro i j h
  rw [C.natAbs_exponent, C.natAbs_exponent] at h
  have he : b.1.symm i = a.1.symm j := C.weight.injective h
  have hp (p : Move s) (l : Index s) :
      chamberSigns hn (pushSigns hn p u) l = chamberSigns hn u (p.1.symm l) := by
    have hh := congrFun ((chamberSigns_comp_iff hn p u _).mpr rfl) (p.1.symm l)
    rwa [Function.comp_apply, Equiv.apply_symm_apply] at hh
  rw [hp,hp,he]

theorem unpermuted_eq (S : Presentation hn hf φ (C.exponent (unpermuted a)))
    (T : Presentation hn hf φ (C.exponent (unpermuted b))) : S.E = T.E := by
  apply MulEquiv.ext
  intro u
  simpa only [pushSigns_unpermuted] using T.reindex_move S u

variable {ι : Type*} [Fintype ι] (L : OrthogonalBlocks φ.toFull ι) {z : PairSigns m}

/-- Character of the occurrence quotient, with signs ordered by absolute weight. -/
def label (S : Presentation hn hf φ (C.exponent (unpermuted a))) (r : RotationSigns z) :
    AddChar (L.family.SOEven (orthogonalBlockCentralizer φ.toFull L).1) ℂ :=
  componentLabel hf L S.E S.signs r

theorem label_apply (S : Presentation hn hf φ (C.exponent (unpermuted a))) (r : RotationSigns z)
    (y : φ.dualCentralizer) :
    S.label L r (componentMap L (specialEquiv φ y)).toAdd =
      (rotationLabel r (toRotationDual m (S.E.symm y)) : ℂ) := by
  have h := componentLabel_apply hf L S.E S.signs r (S.E.symm y)
  rw [S.E.apply_symm_apply] at h
  exact h

theorem label_eq (S : Presentation hn hf φ (C.exponent (unpermuted a)))
    (T : Presentation hn hf φ (C.exponent (unpermuted b))) (r : RotationSigns z) :
    S.label L r = T.label L r := by
  apply AddChar.ext
  intro x
  obtain ⟨y,hy⟩ := ((componentMap_surjective L).comp (specialEquiv φ).surjective)
    (Multiplicative.ofAdd x)
  have hx : (componentMap L (specialEquiv φ y)).toAdd = x := congrArg Multiplicative.toAdd hy
  rw [← hx, label_apply, label_apply, S.unpermuted_eq T]

end Presentation
end SignBlock
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
