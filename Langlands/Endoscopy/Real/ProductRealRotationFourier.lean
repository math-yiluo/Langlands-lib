import Langlands.Endoscopy.Real.ProductRealRotationPairing

/-! # Finite Fourier inversion on the real classes of a geometric rotation orbit -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open EllipticPlanes TorusCocycle

variable {m : ℕ} {z : PairSigns m}

/-- Divide each sign by the sign on the last plane. -/
def relativeSigns (m : ℕ) : PairSigns m →* (Fin m → ℤˣ) where
  toFun t i := t (some i) / t none
  map_one' := by funext i; exact div_self' _
  map_mul' t u := by funext i; simp only [Pi.mul_apply,div_mul_div_comm]

/-- Coordinates on the quotient by the scalar signs. -/
def rotationDualEquiv (m : ℕ) : RotationDual m ≃* (Fin m → ℤˣ) := by
  refine QuotientGroup.liftEquiv _ (φ := relativeSigns m) ?_ ?_
  · intro t
    exact ⟨fun i => Option.elim i 1 t,funext fun i => div_one _⟩
  · ext t
    rw [MonoidHom.mem_ker]
    constructor
    · rintro ⟨u,rfl⟩
      exact funext fun _ => div_self' _
    · intro ht
      refine ⟨t none,funext fun i => ?_⟩
      cases i with
      | none => rfl
      | some i => exact (div_eq_one.mp (congrFun ht i)).symm

theorem card_rotationDual (m : ℕ) : Fintype.card (RotationDual m) = 2 ^ m := by
  rw [Fintype.card_congr (rotationDualEquiv m).toEquiv,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_units_int]

theorem rotationDual_inv (t : RotationDual m) : t⁻¹ = t := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (diagonalSigns m).range t
  rw [← map_inv,show u⁻¹ = u from ellipticSigns_injective m (by rw [map_inv,ellipticSigns_inv])]

theorem rotationLabel_inv (r : RotationSigns z) : (rotationLabel r)⁻¹ = rotationLabel r := by
  apply MonoidHom.ext
  intro t
  change (rotationLabel r t)⁻¹ = _
  rw [← map_inv,rotationDual_inv]

private theorem sum_character_zero (χ : RotationDual m →* ℂˣ) (hχ : χ ≠ 1) :
    ∑ t, (χ t : ℂ) = 0 := by
  obtain ⟨u,hu⟩ : ∃ t, (χ t : ℂ) ≠ 1 := by
    by_contra! h
    exact hχ (MonoidHom.ext fun t => Units.ext (h t))
  have h := Equiv.sum_comp (Equiv.mulLeft u) (fun t => (χ t : ℂ))
  simp only [Equiv.coe_mulLeft,map_mul,Units.val_mul,← Finset.mul_sum] at h
  exact (mul_eq_zero.mp (show ((χ u : ℂ) - 1) * (∑ t, (χ t : ℂ)) = 0 by
    rw [sub_mul,one_mul,h,sub_self])).resolve_left (sub_ne_zero.mpr hu)

/-- Row orthogonality only needs the injectivity of the allowed labels. -/
theorem rotationLabel_orthogonality (r q : RotationSigns z) :
    ∑ t, (rotationLabel r t : ℂ) * (rotationLabel q t : ℂ) = if r = q then (2 : ℂ) ^ m else 0 := by
  by_cases h : r = q
  · subst q
    have he (t : RotationDual m) : (rotationLabel r t : ℂ) * (rotationLabel r t : ℂ) = 1 := by
      rw [← Units.val_mul,← map_mul,show t * t = 1 from inv_eq_iff_mul_eq_one.mp (rotationDual_inv t),
        map_one,Units.val_one]
    simp [he,card_rotationDual]
  · rw [ite_eq_right h]
    have hn : rotationLabel r * rotationLabel q ≠ 1 := by
      intro he
      rw [← rotationLabel_inv q] at he
      exact h (rotationLabel_injective z (mul_inv_eq_one.mp he))
    exact sum_character_zero _ hn

/-- The weighted sum over *real* classes at a dual sign, using the cocycle pairing. -/
def rotationTransform (f : RotationSigns z → ℂ) (t : RotationDual m) : ℂ :=
  ∑ r, (rotationLabel r t : ℂ) * f r

theorem rotationTransform_one (f : RotationSigns z → ℂ) :
    rotationTransform f 1 = ∑ r, f r := by simp [rotationTransform]

/-- The inverse transform recovers a real class value by an average over dual signs. -/
theorem rotationTransform_inversion (f : RotationSigns z → ℂ) (r : RotationSigns z) :
    (∑ t, (rotationLabel r t : ℂ) * rotationTransform f t) / (2 : ℂ) ^ m = f r := by
  unfold rotationTransform
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,rotationLabel_orthogonality,ite_mul,zero_mul]
  simp [mul_comm ((2 : ℂ) ^ m)]

theorem rotationTransform_injective (z : PairSigns m) :
    Function.Injective (rotationTransform (z := z)) := by
  intro f g h
  funext r
  rw [← rotationTransform_inversion f r,← rotationTransform_inversion g r,h]

/-- A constant class function has the character sum of the allowed labels as its profile. -/
theorem rotationTransform_constant_iff (f : RotationSigns z → ℂ) (c : ℂ) :
    (∀ t, rotationTransform f t = (∑ r : RotationSigns z, (rotationLabel r t : ℂ)) * c) ↔
      ∀ r, f r = c := by
  constructor
  · intro h
    have he : rotationTransform f = rotationTransform (z := z) (fun _ => c) := by
      funext t
      rw [h,rotationTransform,Finset.sum_mul]
    exact fun r => congrFun (rotationTransform_injective z he) r
  · intro h t
    simp only [rotationTransform,h,Finset.sum_mul]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
