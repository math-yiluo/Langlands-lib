import Langlands.Global.GeneralLinearResidualDatumScalarEquations

/-! # The Euler polynomial of an inverse weighted translation -/

noncomputable section

set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Unramified _root_.Polynomial

variable {E B : Type} [AddCommGroup E] [Fintype B] {n : ℕ}
  {u : B → ℂˣ} {A : Eigenvalues n} {Y : B → E} {f : E → ℂ}

/-- The inverse of the translation by `y` weighted by `c`. -/
def inverseHeightShift (c : ℂˣ) (y : E) : Module.End ℂ (E → ℂ) where
  toFun g x := (c : ℂ)⁻¹ * g (x - y)
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

theorem inverseHeightShift_pow (c : ℂˣ) (y : E) (i : ℕ) (g : E → ℂ) (x : E) :
    ((inverseHeightShift c y ^ i) g) x = (c : ℂ)⁻¹ ^ i * g (x - i • y) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (c : ℂ)⁻¹ * ((inverseHeightShift c y ^ i) g) (x - y) = _
    rw [ih, pow_succ', mul_assoc, succ_nsmul, sub_sub, add_comm y]

private theorem powerset_cancel (c : B → ℂ) (Z : B → E) (j : B) (hc : c j = -1)
    (hz : Z j = 0) (g : E → ℂ) (x : E) :
    (∑ s ∈ Finset.univ.powerset, (∏ k ∈ s, c k) * g (x + ∑ k ∈ s, Z k)) = 0 := by
  classical
  let S := Finset.univ.erase j
  have hS : j ∉ S := Finset.notMem_erase _ _
  rw [show (Finset.univ : Finset B) = insert j S from
    (Finset.insert_erase (Finset.mem_univ _)).symm, Finset.sum_powerset_insert hS,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s hs => ?_
  have hj : j ∉ s := fun h => hS (Finset.mem_powerset.mp hs h)
  rw [Finset.prod_insert hj, Finset.sum_insert hj, hc, hz]
  simp

private theorem IsHeightHeckeSolution.coeff_shift (hf : IsHeightHeckeSolution u A Y f)
    (j : B) (x : E) {i : ℕ} (hi : i < n + 1) :
    ((Eigenvalues.eulerPolynomial A).coeff i) * ((inverseHeightShift (u j) (Y j) ^ i) f) x =
      ∑ s ∈ Finset.univ.powersetCard i,
        (∏ k ∈ s, (-(u j : ℂ)⁻¹) * (u k : ℂ)) * f (x + ∑ k ∈ s, (Y k - Y j)) := by
  have he := hf ⟨i, hi⟩ (x - i • Y j)
  rw [inverseHeightShift_pow]
  calc
    _ = (-(u j : ℂ)⁻¹) ^ i * (elementaryCoefficient A i * f (x - i • Y j)) := by
      rw [elementaryCoefficient, neg_pow]
      have h : (-1 : ℂ) ^ i * (-1 : ℂ) ^ i = 1 := by rw [← mul_pow]; simp
      linear_combination - ((u j : ℂ)⁻¹ ^ i * (Eigenvalues.eulerPolynomial A).coeff i * f (x - i • Y j)) * h
    _ = _ := by
      rw [← he, Finset.mul_sum, Finset.powersetCard_eq_filter]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hcard : s.card = i := (Finset.mem_filter.mp hs).2
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.sum_sub_distrib, Finset.sum_const,
        hcard, mul_assoc, sub_add_eq_add_sub, add_sub_assoc]

/-- Each inverse weighted shift satisfies the target Euler polynomial on a solution. -/
theorem IsHeightHeckeSolution.aeval_inverseHeightShift (hf : IsHeightHeckeSolution u A Y f)
    (hn : Fintype.card B = n) (j : B) :
    aeval (inverseHeightShift (u j) (Y j)) (Eigenvalues.eulerPolynomial A) f = 0 := by
  funext x
  rw [(Eigenvalues.eulerPolynomial A).as_sum_range_C_mul_X_pow, Eigenvalues.eulerPolynomial_natDegree,
    map_sum, LinearMap.sum_apply, Finset.sum_apply]
  simp only [map_mul, map_pow, aeval_C, aeval_X, Module.End.mul_apply,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  have hcancel := powerset_cancel (fun k => (-(u j : ℂ)⁻¹) * (u k : ℂ))
    (fun k => Y k - Y j) j (by simp) (sub_self _) f x
  rw [Finset.sum_powerset, Finset.card_univ, hn] at hcancel
  exact (Finset.sum_congr rfl (fun i hi => hf.coeff_shift j x (Finset.mem_range.mp hi))).trans hcancel

omit [AddCommGroup E] in
private theorem extract_factor (T : Module.End ℂ (E → ℂ)) (P : (E → ℂ) → Prop)
    (hP : ∀ g, P g → ∀ c : ℂ, P (g - c • T g)) (s : Multiset ℂˣ) (hf : P f) (hn : f ≠ 0)
    (hz : aeval T (s.map (fun z : ℂˣ => 1 - C (z : ℂ) * X)).prod f = 0) :
    ∃ (g : E → ℂ) (z : ℂˣ), P g ∧ g ≠ 0 ∧ z ∈ s ∧ g = (z : ℂ) • T g := by
  induction s using Multiset.induction_on generalizing f with
  | empty => exact (hn (by simpa using hz)).elim
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, map_mul, Module.End.mul_apply,
      map_sub, map_one, map_mul, aeval_C, aeval_X, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply] at hz
    by_cases h : f - (z : ℂ) • T f = 0
    · exact ⟨f, z, hf, hn, Multiset.mem_cons_self _ _, sub_eq_zero.mp h⟩
    obtain ⟨g, w, hg, hgn, hw, he⟩ := ih (hP f hf z) h hz
    exact ⟨g, w, hg, hgn, Multiset.mem_cons_of_mem hw, he⟩

/-- Extract an eigenfunction for a single coordinate, retaining any property stable
under subtraction of scalar multiples of translates. -/
theorem IsHeightHeckeSolution.exists_shift_eigenfunction (hf : IsHeightHeckeSolution u A Y f)
    (hn : Fintype.card B = n) (j : B) {P : (E → ℂ) → Prop}
    (hP : ∀ g, P g → ∀ (c : ℂ) (y : E), P (fun x => g x - c * g (x - y))) (h : P f) (hne : f ≠ 0) :
    ∃ (g : E → ℂ) (z : ℂˣ), P g ∧ g ≠ 0 ∧ z ∈ (A : Multiset ℂˣ) ∧
      ∀ x, (u j : ℂ) * g (x + Y j) = (z : ℂ) * g x := by
  have hstable (g) (hg : P g) (c : ℂ) : P (g - c • inverseHeightShift (u j) (Y j) g) := by
    simpa only [Pi.sub_def, Pi.smul_def, smul_eq_mul, mul_assoc, inverseHeightShift,
      LinearMap.coe_mk, AddHom.coe_mk] using hP g hg (c * (u j : ℂ)⁻¹) (Y j)
  obtain ⟨g, z, hg, hgn, hz, he⟩ := extract_factor _ P hstable (A : Multiset ℂˣ) h hne
    (hf.aeval_inverseHeightShift hn j)
  refine ⟨g, z, hg, hgn, hz, fun x => ?_⟩
  have he' := congrFun he (x + Y j)
  change g (x + Y j) = (z : ℂ) * ((u j : ℂ)⁻¹ * g (x + Y j - Y j)) at he'
  rw [he', add_sub_cancel_right, mul_left_comm, mul_inv_cancel_left₀ (u j).ne_zero]

/-- The system of elementary symmetric equations is stable under translate differences. -/
theorem IsHeightHeckeSolution.sub_translate (hf : IsHeightHeckeSolution u A Y f)
    (c : ℂ) (y : E) : IsHeightHeckeSolution u A Y (fun x => f x - c * f (x - y)) := by
  intro i x
  simp only [mul_sub, Finset.sum_sub_distrib, hf i x]
  rw [mul_left_comm _ c, ← hf i (x - y), Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_left_comm, sub_add_eq_add_sub]

/-- A nonzero solution can be replaced by a simultaneous eigenfunction for every entry
of the tuple. Any additional translate-difference-stable condition is retained. -/
theorem exists_simultaneous_height_eigenfunction (hn : Fintype.card B = n)
    {P : (E → ℂ) → Prop}
    (hP : ∀ g, P g → ∀ (c : ℂ) (y : E), P (fun x => g x - c * g (x - y)))
    (h : P f) (hne : f ≠ 0) (he : ∀ g, P g → IsHeightHeckeSolution u A Y g) :
    ∃ (g : E → ℂ), P g ∧ g ≠ 0 ∧ ∀ j, ∃ z : ℂˣ, z ∈ (A : Multiset ℂˣ) ∧
      ∀ x, (u j : ℂ) * g (x + Y j) = (z : ℂ) * g x := by
  classical
  let Q := fun (s : Finset B) (g : E → ℂ) => P g ∧ ∀ j ∈ s, ∃ z : ℂˣ,
    z ∈ (A : Multiset ℂˣ) ∧ ∀ x, (u j : ℂ) * g (x + Y j) = (z : ℂ) * g x
  have stable (s) (g) (hg : Q s g) (c : ℂ) (y : E) : Q s (fun x => g x - c * g (x - y)) := by
    refine ⟨hP g hg.1 c y, fun j hj => ?_⟩
    obtain ⟨z, hz, heq⟩ := hg.2 j hj
    refine ⟨z, hz, fun x => ?_⟩
    rw [mul_sub, mul_sub, heq, mul_left_comm _ c, ← sub_add_eq_add_sub, heq, mul_left_comm _ c]
  have aux (s : Finset B) : ∃ g, Q s g ∧ g ≠ 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, ⟨h, by simp⟩, hne⟩
    | insert j s _ ih =>
      obtain ⟨g, hg, hgn⟩ := ih
      obtain ⟨k, z, hk, hkn, hz, hzk⟩ :=
        (he g hg.1).exists_shift_eigenfunction hn j (stable s) hg hgn
      refine ⟨k, ⟨hk.1, fun l hl => ?_⟩, hkn⟩
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact ⟨z, hz, hzk⟩
      · exact hk.2 _ hl
  obtain ⟨g, hg, hgn⟩ := aux Finset.univ
  exact ⟨g, hg.1, hgn, fun j => hg.2 j (Finset.mem_univ _)⟩

end Langlands.Global.GeneralLinearResidual
