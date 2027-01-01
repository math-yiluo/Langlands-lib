import Langlands.Endoscopy.Parameter.DeligneCompact
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! # Compact detection by torus interpolation and transvections -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open DeligneExtension Matrix.SpecialLinearGroup Polynomial
open scoped ComplexConjugate

namespace DeligneCompact

private def compact : Subgroup SL₂ where
  carrier := {s | s.val ∈ Matrix.unitaryGroup (Fin 2) ℂ}
  one_mem' := (Matrix.unitaryGroup (Fin 2) ℂ).one_mem
  mul_mem' := (Matrix.unitaryGroup (Fin 2) ℂ).mul_mem
  inv_mem' := by
    intro s hs
    change s.val ∈ Matrix.unitaryGroup (Fin 2) ℂ at hs
    have eq : (s⁻¹).val = star s.val := by
      calc
        _ = (s⁻¹).val * (s.val * star s.val) := by rw [Unitary.mul_star_self_of_mem hs, mul_one]
        _ = _ := by rw [← mul_assoc, ← coe_mul, inv_mul_cancel, coe_one, one_mul]
    change (s⁻¹).val ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [eq]
    exact ⟨by simpa using hs.2, by simpa using hs.1⟩

private theorem compact_closed : IsCompact (compact : Set SL₂) := by
  have hu : IsCompact (Matrix.unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset isClosed_unitary
    intro U hU i j
    exact mem_closedBall_zero_iff.mpr (entry_norm_bound_of_unitary hU i j)
  exact isClosedEmbedding_val.isCompact_preimage hu

private theorem clear_diag {f : SL₂ → ℂ} (hf : Regular f) :
    ∃ (n : ℕ) (p : Polynomial ℂ), ∀ (z : ℂ) (hz : z ≠ 0),
      p.eval z = z ^ n * f (diag2 z hz) := by
  obtain ⟨p,h⟩ := hf
  simp only [h]
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,C a,by simp⟩
  | add p q ih jh =>
    obtain ⟨n,a,ha⟩ := ih
    obtain ⟨m,b,hb⟩ := jh
    refine ⟨n+m,X^m*a + X^n*b,fun z hz => ?_⟩
    rw [eval_add,eval_mul,eval_mul,eval_pow,eval_pow,eval_X,ha z hz,hb z hz,map_add,pow_add]
    ring
  | mul_X p x ih =>
    obtain ⟨n,a,ha⟩ := ih
    obtain ⟨i,j⟩ := x
    fin_cases i <;> fin_cases j
    · refine ⟨n,a*X,fun z hz => ?_⟩
      simp [ha z hz,entries,diag2_coe',mul_assoc]
    · exact ⟨0,0,by simp [entries,diag2_coe']⟩
    · exact ⟨0,0,by simp [entries,diag2_coe']⟩
    · refine ⟨n+1,a,fun z hz => ?_⟩
      simp [ha z hz,entries,diag2_coe',pow_succ]
      field_simp

private theorem diag_mem {z : ℂ} (hz : z ≠ 0) (h : conj z * z = 1) : diag2 z hz ∈ compact := by
  change (diag2 z hz).val ∈ Matrix.unitaryGroup (Fin 2) ℂ
  apply Matrix.mem_unitaryGroup_iff.mpr
  have h' : (conj z)⁻¹ * z⁻¹ = 1 := by rw [← mul_inv, h, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag2_coe', Matrix.mul_apply, Fin.sum_univ_two,
    ← starRingEnd_apply] <;> rw [mul_comm] <;> assumption

private theorem many_unit : Set.Infinite {z : ℂ | conj z * z = 1} := by
  let a (x : ℝ) := (x : ℂ) + Complex.I
  have hn (x : ℝ) : a x ≠ 0 := by
    intro hx
    simpa [a] using congrArg Complex.im hx
  have hn' (x : ℝ) : conj (a x) ≠ 0 := by simpa using hn x
  let f (x : ℝ) := a x / conj (a x)
  have hf : Function.Injective f := by
    intro x y h
    have eq := (div_eq_div_iff (hn' x) (hn' y)).mp h
    have im := congrArg Complex.im eq
    simp [a, Complex.mul_im] at im
    linarith
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨x,rfl⟩
  change conj (f x) * f x = 1
  simp only [f,map_div₀,starRingEnd_self_apply]
  field_simp [hn x,hn' x]

private theorem diagonal {f g : SL₂ → ℂ} (h : Regular f) (k : Regular g)
    (e : ∀ s ∈ compact, f s = g s) (z : ℂ) (hz : z ≠ 0) : f (diag2 z hz) = g (diag2 z hz) := by
  obtain ⟨n,p,hp⟩ := clear_diag h
  obtain ⟨m,q,hq⟩ := clear_diag k
  have he : X^m * p = X^n * q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply many_unit.mono
    intro t ht
    change conj t * t = 1 at ht
    have hne : t ≠ 0 := by rintro rfl; simp at ht
    change Polynomial.eval t _ = Polynomial.eval t _
    rw [eval_mul,eval_mul,eval_pow,eval_pow,eval_X,hp t hne,hq t hne,e _ (diag_mem hne ht)]
    ring
  have a := congrArg (Polynomial.eval z) he
  simp only [eval_mul,eval_pow,eval_X,hp z hz,hq z hz] at a
  rw [mul_left_comm] at a
  exact mul_left_cancel₀ (pow_ne_zero m hz) (mul_left_cancel₀ (pow_ne_zero n hz) a)

private def a : SL₂ := ⟨!![3/5,-4/5;4/5,3/5], by norm_num [Matrix.det_fin_two]⟩
private def b : SL₂ := ⟨!![4/5,3/5;-3/5,4/5], by norm_num [Matrix.det_fin_two]⟩
private def w : SL₂ := ⟨!![0,-1;1,0], by norm_num [Matrix.det_fin_two]⟩

private theorem rotations : a ∈ compact ∧ b ∈ compact ∧ w ∈ compact := by
  refine ⟨?_,?_,?_⟩
  all_goals
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [a,b,w,Matrix.mul_apply,Fin.sum_univ_two,← starRingEnd_apply,map_ofNat]

private theorem shear (H : Subgroup SL₂) (hk : compact ≤ H)
    (hd : ∀ z : ℂ, ∀ hz : z ≠ 0, diag2 z hz ∈ H) (t : ℂ) :
    transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t ∈ H := by
  have base : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-7/12 : ℂ) ∈ H := by
    have eq : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) (-7/12 : ℂ) =
        a * diag2 (3/4) (by norm_num) * b := by
      apply Subtype.ext
      rw [coe_mul,coe_mul,transvection_coe,diag2_coe']
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
        norm_num [a,b,Matrix.transvection]
    rw [eq]
    exact H.mul_mem (H.mul_mem (hk rotations.1) (hd _ _)) (hk rotations.2.1)
  by_cases ht : t = 0
  · rw [ht,transvection_coeff_zero]; exact H.one_mem
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-12/7 * t) (by decide : 0 < 2)
  have hn : z ≠ 0 := by
    rintro rfl
    simp [ht] at hz
  have eq : transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t =
      diag2 z hn * transvection zero_ne_one (-7/12) * (diag2 z hn)⁻¹ := by
    rw [diag2_inv]
    apply Subtype.ext
    rw [coe_mul,coe_mul,transvection_coe,diag2_coe',diag2_coe',transvection_coe]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
      simp [hn]
    linear_combination (7/12) * hz
  rw [eq]
  exact H.mul_mem (H.mul_mem (hd _ _) base) (H.inv_mem (hd _ _))

end DeligneCompact
open DeligneCompact

/-- The compact subgroup detecting algebraic subgroups can be chosen unitary. -/
theorem deligneCompact_unitary :
    ∃ K : Subgroup SL₂, IsCompact (K : Set SL₂) ∧
      (∀ s ∈ K, s.val ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ∀ H : Subgroup SL₂, K ≤ H →
        (∀ s : SL₂, (∀ f g : SL₂ → ℂ, Regular f → Regular g →
          (∀ t ∈ H, f t = g t) → f s = g s) → s ∈ H) → H = ⊤ := by
  refine ⟨compact,compact_closed,fun _ hs => hs,?_⟩
  intro H hk halg
  have hd (z : ℂ) (hz : z ≠ 0) : diag2 z hz ∈ H :=
    halg _ fun _ _ hf hg h => diagonal hf hg (fun s hs => h s (hk hs)) z hz
  apply top_unique
  intro s _
  refine Matrix.SL2.transvection_induction (fun t => t ∈ H) ?_ (fun _ _ => H.mul_mem) s
  intro i j h c
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact shear H hk hd c
  · have eq : transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c =
        w * transvection zero_ne_one (-c) * w⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      apply Subtype.ext
      rw [coe_mul,coe_mul,transvection_coe,transvection_coe]
      ext i j
      fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two] <;>
        simp [w]
    change transvection (one_ne_zero : (1 : Fin 2) ≠ 0) c ∈ H
    rw [eq]
    exact H.mul_mem (H.mul_mem (hk rotations.2.2) (shear H hk hd _)) (H.inv_mem (hk rotations.2.2))
  · exact (h rfl).elim

theorem deligneCompact : DeligneCompactStatement := by
  obtain ⟨K, hK, -, hd⟩ := deligneCompact_unitary
  exact ⟨K, hK, hd⟩

end Langlands.Endoscopy.Parameter
