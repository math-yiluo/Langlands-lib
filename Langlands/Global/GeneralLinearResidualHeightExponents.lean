import Langlands.Global.GeneralLinearResidualHeightAnnihilator
import Langlands.Analysis.ContinuousCharacterReal
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Exponents along lines of Hecke displacements -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Unramified

variable {E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype B] {n : ℕ}
  {u : B → ℂˣ} {A : Eigenvalues n} {Y : B → E} {f : E → ℂ}

/-- Translation by `y` multiplies the function by a nonzero constant. -/
def HasScalarHeightTranslation (f : E → ℂ) (y : E) : Prop :=
  ∃ c : ℂˣ, ∀ x, f (x + y) = (c : ℂ) * f x

omit [NormedSpace ℝ E] in
theorem HasScalarHeightTranslation.sub_translate {y : E} (hf : HasScalarHeightTranslation f y)
    (c : ℂ) (z : E) : HasScalarHeightTranslation (fun x => f x - c * f (x - z)) y := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, fun x => ?_⟩
  dsimp only
  rw [ha, ← sub_add_eq_add_sub, ha, mul_sub, mul_left_comm c]

theorem exists_exponent_of_two_shifts {y : E} {a b : ℝ} (hab : Irrational (a / b))
    (hc : Continuous f) (hn : f ≠ 0) (ha : HasScalarHeightTranslation f (a • y))
    (hb : HasScalarHeightTranslation f (b • y)) :
    ∃ z : ℂ, ∀ (t : ℝ) (x : E), f (x + t • y) = Complex.exp (z * t) * f x := by
  obtain ⟨w, hw⟩ := Function.ne_iff.mp hn
  change f w ≠ 0 at hw
  have hsub (t : ℝ) (ht : t ∈ AddSubgroup.closure ({a, b} : Set ℝ)) :
      HasScalarHeightTranslation f (t • y) := by
    induction ht using AddSubgroup.closure_induction with
    | mem t ht => rcases ht with rfl | rfl <;> assumption
    | zero => exact ⟨1, by simp⟩
    | add r s _ _ hr hs =>
      obtain ⟨u, hu⟩ := hr
      obtain ⟨v, hv⟩ := hs
      refine ⟨v * u, fun x => ?_⟩
      rw [add_smul, ← add_assoc, hv, hu, Units.val_mul, mul_assoc]
    | neg r _ hr =>
      obtain ⟨u, hu⟩ := hr
      refine ⟨u⁻¹, fun x => ?_⟩
      have he := hu (x - r • y)
      rw [sub_add_cancel] at he
      rw [neg_smul, ← sub_eq_add_neg, Units.val_inv_eq_inv_val, he, inv_mul_cancel_left₀ u.ne_zero]
  let χ := fun t : ℝ => f (w + t • y) / f w
  have hχ : Continuous χ := by unfold χ; fun_prop
  have htrans (x : E) : (fun t : ℝ => f (x + t • y)) = fun t => χ t * f x := by
    have hcl : IsClosed {t : ℝ | f (x + t • y) = χ t * f x} := isClosed_eq (by fun_prop) (by fun_prop)
    funext r
    refine closure_minimal ?_ hcl ((dense_addSubgroupClosure_pair_iff.mpr hab) r)
    intro t ht
    obtain ⟨u, hu⟩ := hsub t ht
    simp only [Set.mem_ofPred_eq, χ, hu, mul_div_cancel_right₀ _ hw]
  have hadd (r s : ℝ) : χ (r + s) = χ r * χ s := by
    change f (w + (r + s) • y) / f w = _
    rw [add_smul, add_comm (r • y), ← add_assoc]
    have he := congrFun (htrans (w + s • y)) r
    change f (w + s • y + r • y) = χ r * f (w + s • y) at he
    rw [he, mul_div_assoc]
  obtain ⟨z, hz⟩ := ContinuousCharacterReal.exists_eq_exp hχ (by simp [χ, hw]) hadd
  refine ⟨z, fun t x => ?_⟩
  rw [← hz]
  exact congrFun (htrans x) t

omit [NormedSpace ℝ E] in
private theorem extract_shifts (hn : Fintype.card B = n) {P : (E → ℂ) → Prop}
    (hP : ∀ g, P g → ∀ (c : ℂ) (y : E), P (fun x => g x - c * g (x - y)))
    (h : P f) (hne : f ≠ 0) (he : ∀ g, P g → IsHeightHeckeSolution u A Y g) :
    ∃ g, P g ∧ g ≠ 0 ∧ ∀ j, HasScalarHeightTranslation g (Y j) := by
  obtain ⟨g, hg, hgn, hu⟩ := exists_simultaneous_height_eigenfunction hn hP h hne he
  refine ⟨g, hg, hgn, fun j => ?_⟩
  obtain ⟨z, -, hz⟩ := hu j
  refine ⟨(u j)⁻¹ * z, fun x => ?_⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, ← hz, inv_mul_cancel_left₀ (u j).ne_zero]

/-- Two systems with incommensurable step sizes on the same directions give one
nonzero solution transforming exponentially along each of those directions. -/
theorem exists_simultaneous_height_exponents (hn : Fintype.card B = n)
    {P : (E → ℂ) → Prop} (hP : ∀ g, P g → ∀ (c : ℂ) (y : E), P (fun x => g x - c * g (x - y)))
    (hc : ∀ g, P g → Continuous g) (h : P f) (hne : f ≠ 0)
    {a b : ℝ} (hab : Irrational (a / b)) {v : B → ℂˣ} {D : Eigenvalues n}
    (ha : ∀ g, P g → IsHeightHeckeSolution u A (fun j => a • Y j) g)
    (hb : ∀ g, P g → IsHeightHeckeSolution v D (fun j => b • Y j) g) :
    ∃ g, P g ∧ g ≠ 0 ∧ ∀ j, ∃ z : ℂ, ∀ (t : ℝ) (x : E),
      g (x + t • Y j) = Complex.exp (z * t) * g x := by
  obtain ⟨g, hg, hgn, hga⟩ := extract_shifts hn hP h hne ha
  let Q := fun k => P k ∧ ∀ j, HasScalarHeightTranslation k (a • Y j)
  have hQ (k) (hk : Q k) (c : ℂ) (y : E) : Q (fun x => k x - c * k (x - y)) :=
    ⟨hP k hk.1 c y, fun j => (hk.2 j).sub_translate c y⟩
  obtain ⟨k, hk, hkn, hkb⟩ := extract_shifts hn hQ (f := g) ⟨hg, hga⟩ hgn (fun l hl => hb l hl.1)
  exact ⟨k, hk.1, hkn, fun j => exists_exponent_of_two_shifts hab (hc k hk.1) hkn (hk.2 j) (hkb j)⟩

end Langlands.Global.GeneralLinearResidual
