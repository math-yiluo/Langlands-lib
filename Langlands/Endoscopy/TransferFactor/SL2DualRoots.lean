import Langlands.Endoscopy.TransferFactor.SL2
import Langlands.Endoscopy.Data.SL2EllipticTorusProof
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Dual root groups for the elliptic SL₂ comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.TransferFactor.SL2

open Data.SL2EllipticTorus Parameter Multiplicative

theorem j_powers (z : ℂˣ) : j (zpowersHom ℂˣ z) = torus z := by
  change torus (z ^ (1 : ℤ)) = _
  rw [zpow_one]

theorem j_injective : Function.Injective j := by
  intro a b h
  have he : a (ofAdd 1) = b (ofAdd 1) := torus_injective h
  apply MonoidHom.ext
  intro x
  have hx : x = (ofAdd (1 : ℤ)) ^ toAdd x := by
    change x = ofAdd (toAdd x • (1 : ℤ))
    simp
  rw [hx, map_zpow, map_zpow, he]

theorem j_range : j.range = torusGroup := by
  apply le_antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨t (ofAdd 1), rfl⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, j_powers z⟩

theorem j_centralizer {g : ComplexGL 3} (hg : g ∈ dualGroup)
    (hc : ∀ t, g * j t = j t * g) : g ∈ j.range := by
  have h (z : ℂˣ) : g * torus z = torus z * g := by rw [← j_powers]; exact hc _
  rw [j_range]
  rcases centralizer_sElt hg (h (-1)).symm with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨t, rfl⟩
  · let z := Units.mk0 (2 : ℂ) (by norm_num)
    have he := h z
    rw [mul_assoc, ← mul_assoc (torus z), ← map_mul, mul_comm z, map_mul, mul_assoc,
      mul_left_cancel_iff] at he
    have hs := mul_self_eq_one_of_commute_weyl ⟨z, rfl⟩ he.symm
    rw [← map_mul, ← map_one torus] at hs
    have hv := congrArg Units.val (torus_injective hs)
    norm_num [z] at hv

/-- The two opposite root maps, scaled by the same constant in the adjoint basis. -/
def dualRoot (a : ℂ) (i : Bool) : Multiplicative ℂ →* ComplexGL 3 where
  toFun c := if i then upper (a * toAdd c) else lower (a * toAdd c)
  map_one' := by
    cases i
    · apply Units.ext
      change lowerMatrix (a * 0) = 1
      rw [mul_zero, lowerMatrix_zero]
    · apply Units.ext
      change upperMatrix (a * 0) = 1
      rw [mul_zero, upperMatrix_zero]
  map_mul' c d := by
    cases i
    · apply Units.ext
      change lowerMatrix (a * (toAdd c + toAdd d)) = lowerMatrix _ * lowerMatrix _
      rw [lowerMatrix_mul, mul_add]
    · apply Units.ext
      change upperMatrix (a * (toAdd c + toAdd d)) = upperMatrix _ * upperMatrix _
      rw [upperMatrix_mul, mul_add]

theorem dualRoot_injective {a : ℂ} (ha : a ≠ 0) (i : Bool) :
    Function.Injective (dualRoot a i) := by
  intro c d h
  apply toAdd.injective
  apply mul_left_cancel₀ ha
  apply mul_left_cancel₀ (show (-2 : ℂ) ≠ 0 by norm_num)
  cases i
  · exact congrArg (fun g : ComplexGL 3 => g.val 1 0) h
  · exact congrArg (fun g : ComplexGL 3 => g.val 0 1) h

private theorem upper_action (z : ℂˣ) (a c : ℂ) :
    torus z * upper (a * c) * (torus z)⁻¹ = upper (a * (z * c)) := by
  rw [← map_inv]
  apply Units.ext
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [upper, upperMatrix, torus, torusMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Units.val_inv_eq_inv_val] <;> field_simp

private theorem lower_action (z : ℂˣ) (a c : ℂ) :
    torus z * lower (a * c) * (torus z)⁻¹ = lower (a * (↑z⁻¹ * c)) := by
  rw [← map_inv]
  apply Units.ext
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [lower, lowerMatrix, torus, torusMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Units.val_inv_eq_inv_val] <;> field_simp

variable {W : Type} [Group W]

theorem dualRoot_hom (a : ℂ) (i : Bool) :
    IsDualRootHom (lgroup W).untwisted.group j (if i then 1 else -1) (dualRoot a i) := by
  constructor
  · intro c
    cases i
    · exact ⟨lower_mem _, Subgroup.mem_top _⟩
    · exact ⟨upper_mem _, Subgroup.mem_top _⟩
  · intro t c
    cases i
    · have e : t (ofAdd (-1)) = (t (ofAdd 1))⁻¹ := map_inv t _
      simp only [Bool.false_eq_true, ite_false, e]
      exact lower_action _ a _
    · exact upper_action _ a _

private theorem half_square {z : ℂˣ} (hz : z ≠ 1) {g : ComplexGL 3}
    (hg : g ∈ dualGroup) (he : torus z * g = g * torus z) : g * g ∈ torusGroup := by
  let v : Fin 3 → ℂ := ![(z : ℂ), 1, ↑z⁻¹]
  have hdiag : (torus z).val = Matrix.diagonal v := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [v, torus_val, torusMatrix, Matrix.diagonal]
  have hs (i k : Fin 3) (h : v i = v k) :
      ![(-1 : ℂ), 1, -1] i = ![(-1 : ℂ), 1, -1] k := by
    have hn : (z : ℂ) ≠ 1 := fun e => hz (Units.ext e)
    fin_cases i <;> fin_cases k <;> simp [v, hn, Ne.symm hn] at h ⊢
  have hc : sElt * g = g * sElt := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, sElt_val]
    have h := congrArg Units.val he
    rw [Units.val_mul, Units.val_mul, hdiag] at h
    ext i k
    have e := congrFun (congrFun h i) k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at e ⊢
    rw [mul_comm (g.val i k)] at e ⊢
    by_cases h0 : g.val i k = 0
    · simp [h0]
    · rw [hs i k (mul_right_cancel₀ h0 e)]
  rcases centralizer_sElt hg hc with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact torusGroup.mul_mem ⟨t, rfl⟩ ⟨t, rfl⟩
  · have hh := weyl_conj_torus t
    rw [weyl_inv] at hh
    rw [mul_assoc, ← mul_assoc weyl, hh, ← map_mul, mul_inv_cancel, map_one]
    exact torusGroup.one_mem

private theorem exists_double {n : ℤ} (hn : n ≠ 0) : ∃ z : ℂˣ, (↑(z ^ n) : ℂ) = 2 := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (Int.natAbs_pos.mpr hn)
  have h0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow (Int.natAbs_pos.mpr hn).ne'] at hx
    norm_num at hx
  let z := Units.mk0 x h0
  have h : (↑(z ^ (n.natAbs : ℤ)) : ℂ) = 2 := by rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact hx
  rcases Int.natAbs_eq n with he | he
  · exact ⟨z, by rwa [he]⟩
  · exact ⟨z⁻¹, by rwa [he, zpow_neg, inv_zpow, inv_inv]⟩

variable {grp : Subgroup (ComplexGL 3 × W)} {n : ℤ}
  {u : Multiplicative ℂ →* ComplexGL 3}

/-- No nonzero weight occurs in the torus, even for abstract additive homomorphisms. -/
theorem eq_one_of_toral (hn : n ≠ 0) (h : IsDualRootHom grp j n u)
    (ht : ∀ c, u c ∈ torusGroup) : u = 1 := by
  obtain ⟨z, hz⟩ := exists_double hn
  apply MonoidHom.ext
  intro c
  have he := h.2 (zpowersHom ℂˣ z) c
  rw [j_powers] at he
  change _ = u (ofAdd ((↑(z ^ n) : ℂ) * toAdd c)) at he
  rw [hz, two_mul, ofAdd_add, ofAdd_toAdd, map_mul] at he
  obtain ⟨t, ht⟩ := ht c
  rw [← ht, ← map_mul, mul_comm z, map_mul, mul_inv_cancel_right] at he
  rw [← ht]
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

/-- The only possible nonzero weights of root groups in the adjoint model are `±1`. -/
theorem dualRoot_weight (hn : n ≠ 0) (hu : u ≠ 1)
    (h : IsDualRootHom (lgroup W).untwisted.group j n u) : n = 1 ∨ n = -1 := by
  by_contra hbad
  have hl : 1 < n.natAbs := by omega
  have hpos : n.natAbs ≠ 0 := by omega
  obtain ⟨z, hr⟩ : ∃ z : ℂˣ, IsPrimitiveRoot z n.natAbs :=
    ⟨_, (Complex.isPrimitiveRoot_exp n.natAbs hpos).isUnit_unit hpos⟩
  have hz : z ^ n = 1 := (hr.zpow_eq_one_iff_dvd n).mpr (by
    rcases Int.natAbs_eq n with he | he <;> rw [he] <;> simp)
  apply hu
  apply eq_one_of_toral hn h
  intro c
  let b := ofAdd (toAdd c / 2)
  have hbc : b * b = c := by
    apply toAdd.injective
    change toAdd c / 2 + toAdd c / 2 = toAdd c
    ring
  rw [← hbc, map_mul]
  refine half_square (hr.ne_one hl) (h.1 b).1 ?_
  have he := h.2 (zpowersHom ℂˣ z) b
  change j (zpowersHom ℂˣ z) * u b * (j (zpowersHom ℂˣ z))⁻¹ =
    u (ofAdd ((↑(z ^ n) : ℂ) * toAdd b)) at he
  rw [j_powers, hz, Units.val_one, one_mul, ofAdd_toAdd] at he
  exact mul_inv_eq_iff_eq_mul.mp he

end Langlands.Endoscopy.TransferFactor.SL2
