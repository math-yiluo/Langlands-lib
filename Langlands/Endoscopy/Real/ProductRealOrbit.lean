import Langlands.Endoscopy.Real.ProductRealDenominator
import Langlands.Endoscopy.Real.ProductRealRegular

/-! # Distinct characters in an oriented compact Weyl orbit -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

variable {s : Shape} {k : s.I → ℕ}

/-- In type D the support lies in one coset of the even signed permutations. -/
def Oriented (c : Move s → ℂ) : Prop :=
  s.NO % 2 = 1 ∨ ∀ w v, c w ≠ 0 → c v ≠ 0 → flips w = flips v

private theorem flip_unique {w v : Move s} (hf : flips w = flips v) (i : Index s)
    (he : ∀ j, j ≠ i → w.2 j = v.2 j) : w.2 i = v.2 i := by
  let f (u : Move s) (j : Index s) : ℂ := if u.2 j then -1 else 1
  let A := Finset.univ.erase i
  have hA : ∏ j ∈ A, f w j = ∏ j ∈ A, f v j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    unfold f
    rw [he j (Finset.mem_erase.mp hj).1]
  have hn : ∏ j ∈ A, f v j ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    unfold f; split <;> simp
  have eq : f w i = f v i := by
    apply mul_left_cancel₀ hn
    conv_lhs => rw [← hA]
    unfold A
    rw [Finset.prod_erase_mul _ _ (Finset.mem_univ i), Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    exact hf
  cases hw : w.2 i <;> cases hv : v.2 i <;> first | rfl | norm_num [f, hw, hv] at eq

namespace Chamber

variable (C : Chamber s k)

def exponent (w : Move s) (i : Index s) : ℤ :=
  let j := w.1.symm i
  if w.2 j then -(C.weight j : ℤ) else C.weight j

def monomial (w : Move s) : Torus s →* ℂ where
  toFun t := ∏ i, ((t i ^ C.exponent w i : Circle) : ℂ)
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, mul_zpow, Circle.coe_mul, Finset.prod_mul_distrib]

theorem monomial_continuous (w : Move s) : Continuous (C.monomial w) := by
  change Continuous (fun t : Torus s => ∏ i, ((t i ^ C.exponent w i : Circle) : ℂ))
  exact continuous_finsetProd _ fun i _ => ((continuous_apply i).zpow _).subtype_val

theorem monomial_apply (w : Move s) (t : Torus s) :
    C.monomial w t = ∏ j, (act w (coords t) j : ℂ) ^ C.weight j := by
  change ∏ i, ((t i ^ C.exponent w i : Circle) : ℂ) = _
  rw [← Equiv.prod_comp w.1]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [exponent, Equiv.symm_apply_apply, act, coords]
  split <;> simp [Units.val_inv_eq_inv_val]

theorem monomial_single (w : Move s) (i : Index s) (z : Circle) :
    C.monomial w (fun j => if j = i then z else 1) = ((z ^ C.exponent w i : Circle) : ℂ) := by
  simp only [monomial, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · simp
  · intro j _ h; simp [h]

theorem monomial_eq {w v : Move s} (h : C.monomial w = C.monomial v) :
    C.exponent w = C.exponent v := by
  funext i
  apply zpow_separate
  intro z
  exact Circle.ext (by rw [← C.monomial_single, h, C.monomial_single])

theorem orbit_injective {w v : Move s} (hpar : s.NO % 2 = 1 ∨ flips w = flips v)
    (h : C.monomial w = C.monomial v) : w = v := by
  have he := C.monomial_eq h
  have ha (u : Move s) (i : Index s) : (C.exponent u i).natAbs = C.weight (u.1.symm i) := by
    unfold exponent
    dsimp only
    split <;> simp
  have hp : w.1 = v.1 := by
    apply Equiv.symm_bijective.1
    apply Equiv.ext; intro i
    apply C.weight.injective
    rw [← ha, ← ha, he]
  have hs (j : Index s) (hj : C.weight j ≠ 0) : w.2 j = v.2 j := by
    have hh := congrFun he (v.1 j)
    simp only [exponent, hp, Equiv.symm_apply_apply] at hh
    cases hw : w.2 j <;> cases hv : v.2 j <;> simp only [hw, hv, Bool.false_eq_true, ↓reduceIte] at hh ⊢ <;> omega
  refine Prod.ext hp (funext fun i => ?_)
  by_cases hi : C.weight i = 0
  · rcases hpar with hodd | hf
    · exact ((C.positive hodd i).ne' hi).elim
    · exact flip_unique hf i fun j hji => hs j (hi ▸ C.weight.injective.ne hji)
  · exact hs i hi

theorem independent {c : Move s → ℂ} (hc : Oriented c) :
    LinearIndependent ℂ (fun w : {w : Move s // c w ≠ 0} => (C.monomial w.val : Torus s → ℂ)) := by
  let F (w : {w : Move s // c w ≠ 0}) := C.monomial w.val
  have hi : Function.Injective F := by
    intro w v h
    apply Subtype.ext
    exact C.orbit_injective (w := w.val) (v := v.val)
      (Or.imp_right (fun hp => hp _ _ w.property v.property) hc) h
  exact (linearIndependent_monoidHom (Torus s) ℂ).comp F hi


/-- A nontrivial expansion supported in one orientation has a nonzero
regular value. No formula for the individual nonzero coefficients is needed. -/
theorem nonvanishing {c : Move s → ℂ} (hc : Oriented c) (h0 : ∃ w, c w ≠ 0) :
    ∃ t, Regular t ∧ expansion C.place k c t ≠ 0 := by
  by_contra! h
  let I := {w : Move s // c w ≠ 0}
  let a (i : I) := c i.val / orientation i.val
  let f (t : Torus s) := ∑ i : I, a i * C.monomial i.val t
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (C.monomial_continuous i.val)
  have hreg : {t : Torus s | Regular (coords t)} ⊆ {t | f t = 0} := by
    intro t ht
    change f t = 0
    calc
      _ = ∑ w, c w / orientation w * C.monomial w t := by
        refine Fintype.sum_of_injective (fun i : I => i.val) Subtype.val_injective _ _ ?_ (fun _ => rfl)
        intro w hw
        have hz : c w = 0 := by
          by_contra hne
          exact hw ⟨⟨w,hne⟩,rfl⟩
        rw [hz, zero_div, zero_mul]
      _ = 0 := by
        simp only [monomial_apply]
        rw [← C.expansion_mul c ht, h _ ht, zero_mul]
  have hall (t : Torus s) : f t = 0 :=
    closure_minimal hreg (isClosed_eq hf continuous_const) (dense_regular s t)
  have hsum : ∑ i : I, a i • (C.monomial i.val : Torus s → ℂ) = 0 := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact hall t
  obtain ⟨w, hw⟩ := h0
  exact div_ne_zero hw (orientation_ne w)
    ((Fintype.linearIndependent_iff.mp (C.independent hc)) a hsum ⟨w,hw⟩)

end Chamber
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
