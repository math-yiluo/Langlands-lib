import Langlands.Endoscopy.Parameter.WeilDelignePair
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Langlands.Endoscopy.Parameter.DeligneExtension
open Polynomial Matrix.SpecialLinearGroup

/-- Polynomial dependence on the entries of an element of SL₂. -/
def Regular (f : SL₂ → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ s, f s = MvPolynomial.eval (entries s) p

variable {f g : SL₂ → ℂ}

theorem regular_const (a : ℂ) : Regular (fun _ => a) :=
  ⟨MvPolynomial.C a, fun _ => by simp⟩

theorem Regular.add (h : Regular f) (k : Regular g) : Regular (fun s => f s + g s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q, fun s => by simp only [map_add, hp, hq]⟩

theorem Regular.mul (h : Regular f) (k : Regular g) : Regular (fun s => f s * g s) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q, fun s => by simp only [map_mul, hp, hq]⟩

theorem regular_sum {ι : Type*} [Fintype ι] {r : ι → SL₂ → ℂ} (h : ∀ i, Regular (r i)) :
    Regular (fun s => ∑ i, r i s) := by
  unfold Regular at *
  choose p hp using h
  exact ⟨∑ i, p i, fun s => by simp only [map_sum, hp]⟩

theorem Regular.inv (h : Regular f) : Regular (fun s => f s⁻¹) := by
  obtain ⟨p,hp⟩ := h
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact regular_const _
  | add p q ih jh => simp only [map_add]; exact ih.add jh
  | mul_X p x ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply ih.mul
    obtain ⟨i,j⟩ := x
    fin_cases i <;> fin_cases j <;> simp [entries, coe_inv, Matrix.adjugate_fin_two]
    · exact ⟨MvPolynomial.X (1,1), fun s => by simp [entries]⟩
    · exact ⟨-MvPolynomial.X (0,1), fun s => by simp [entries]⟩
    · exact ⟨-MvPolynomial.X (1,0), fun s => by simp [entries]⟩
    · exact ⟨MvPolynomial.X (0,0), fun s => by simp [entries]⟩

private def chartX (x : ℂ) (hx : x ≠ 0) (y : ℂ) : SL₂ :=
  ⟨!![x, 0; y, x⁻¹], by simp [Matrix.det_fin_two, hx]⟩

private def chartY (y : ℂ) (hy : y ≠ 0) (x : ℂ) : SL₂ :=
  ⟨!![x, -y⁻¹; y, 0], by simp [Matrix.det_fin_two, hy]⟩

private theorem Regular.chartY_continuous (h : Regular f) (y : ℂ) (hy : y ≠ 0) :
    Continuous (fun x => f (chartY y hy x)) := by
  obtain ⟨p,hp⟩ := h
  simp only [hp]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add p q ih jh => simp only [map_add]; exact ih.add jh
  | mul_X p x ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    apply ih.mul
    obtain ⟨i,j⟩ := x
    fin_cases i <;> fin_cases j <;> simp [entries, chartY] <;> fun_prop

private theorem Regular.chartX_polynomial (h : Regular f) :
    ∃ d : ℕ, ∀ (x : ℂ) (hx : x ≠ 0), ∃ p : ℂ[X], p.natDegree ≤ d ∧
      ∀ y, f (chartX x hx y) = p.eval y := by
  obtain ⟨P,hP⟩ := h
  simp only [hP]
  clear hP
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, fun x hx => ⟨C a, by simp, fun y => by simp⟩⟩
  | add p q ih jh =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := jh
    refine ⟨max d e, fun x hx => ?_⟩
    obtain ⟨u,hu,eu⟩ := hd x hx
    obtain ⟨v,hv,ev⟩ := he x hx
    exact ⟨u+v, natDegree_add_le _ _ |>.trans (max_le_max hu hv), fun y => by rw [map_add, eu, ev, eval_add]⟩
  | mul_X p i ih =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d+1, fun x hx => ?_⟩
    obtain ⟨u,hu,eu⟩ := hd x hx
    have hi : ∃ q : ℂ[X], q.natDegree ≤ 1 ∧ ∀ y, entries (chartX x hx y) i = q.eval y := by
      obtain ⟨r,s⟩ := i
      fin_cases r <;> fin_cases s
      · exact ⟨C x, by simp, fun y => by simp [entries, chartX]⟩
      · exact ⟨0, by simp, fun y => by simp [entries, chartX]⟩
      · exact ⟨X, by simp, fun y => by simp [entries, chartX]⟩
      · exact ⟨C x⁻¹, by simp, fun y => by simp [entries, chartX]⟩
    obtain ⟨v,hv,ev⟩ := hi
    exact ⟨u*v, natDegree_mul_le.trans (Nat.add_le_add hu hv), fun y => by
      rw [map_mul, MvPolynomial.eval_X, eu, ev, eval_mul]⟩

private theorem column_eq (hu : ∀ a z, f (a * deligneRoot z) = f a)
    (a b : SL₂) (hx : a.val 0 0 = b.val 0 0) (hy : a.val 1 0 = b.val 1 0) : f a = f b := by
  have hd := a.property
  rw [Matrix.det_fin_two] at hd
  have h₀ : (a⁻¹ * b).val 0 0 = 1 := by
    simp only [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      ← hx, ← hy]
    simp
    linear_combination hd
  have h₁ : (a⁻¹ * b).val 1 0 = 0 := by
    simp [coe_mul, coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      ← hx, ← hy, mul_comm]
  have h₂ := (a⁻¹ * b).property
  rw [Matrix.det_fin_two, h₀, h₁, mul_zero, sub_zero, one_mul] at h₂
  have he : a⁻¹ * b = deligneRoot ((a⁻¹ * b).val 0 1) := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · exact h₀
    · rfl
    · exact h₁
    · exact h₂
  exact (hu a _).symm.trans (congrArg f (inv_mul_eq_iff_eq_mul.mp he).symm)

/-- The first column induces a continuous extension across the origin for
regular functions invariant under right upper unipotents. -/
theorem Regular.extend (h : Regular f) (hu : ∀ a z, f (a * deligneRoot z) = f a) :
    ∃ H : ℂ × ℂ → ℂ, Continuous H ∧ ∀ a : SL₂, H (a.val 0 0, a.val 1 0) = f a := by
  obtain ⟨d,hd⟩ := h.chartX_polynomial
  let s := Finset.range (d+1)
  let v : ℕ → ℂ := fun i => ((i+1 : ℕ) : ℂ)
  have hv (i) : v i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
  have hi : Function.Injective v := fun i j e => Nat.succ.inj (Nat.cast_injective e)
  let r (x : ℂ) (i : ℕ) := f (chartY (v i) (hv i) x)
  let H (w : ℂ × ℂ) := (Lagrange.interpolate s v (r w.1)).eval w.2
  have hc : Continuous H := by
    simp only [H, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C]
    exact continuous_finsetSum _ fun i _ =>
      ((h.chartY_continuous _ (hv i)).comp continuous_fst).mul
        ((Lagrange.basis s v i).continuous.comp continuous_snd)
  have hx (x : ℂ) (h₀ : x ≠ 0) (y : ℂ) : H (x,y) = f (chartX x h₀ y) := by
    obtain ⟨p,hp,ep⟩ := hd x h₀
    have hdeg : p.degree < s.card := by
      apply lt_of_le_of_lt degree_le_natDegree
      exact_mod_cast (show p.natDegree < s.card by simp [s, hp])
    have e : p = Lagrange.interpolate s v (r x) := by
      refine Lagrange.eq_interpolate_of_eval_eq _ hi.injOn hdeg fun i _ => ?_
      rw [← ep]
      exact column_eq hu _ _ rfl rfl
    exact (congrArg (eval y) e.symm).trans (ep y).symm
  refine ⟨H,hc,fun a => ?_⟩
  by_cases ha : a.val 0 0 ≠ 0
  · rw [hx _ ha]
    exact column_eq hu _ _ rfl rfl
  push Not at ha
  have hb : a.val 1 0 ≠ 0 := by
    intro h₀
    have he := a.property
    rw [Matrix.det_fin_two, ha, h₀, zero_mul, mul_zero, sub_zero] at he
    exact zero_ne_one he
  have ey : (fun x => H (x,a.val 1 0)) = fun x => f (chartY (a.val 1 0) hb x) := by
    refine Continuous.ext_on (dense_compl_singleton 0)
      (hc.comp (continuous_id.prodMk continuous_const)) (h.chartY_continuous _ hb) ?_
    intro x h₀
    exact (hx x h₀ _).trans (column_eq hu _ _ rfl rfl)
  exact (congrFun ey (a.val 0 0)).trans (column_eq hu _ _ rfl rfl)

end Langlands.Endoscopy.Parameter.DeligneExtension

namespace Langlands.Endoscopy.Parameter
universe u v

/-- Recover the conjugacy class from the graph action and infinitesimal
upper root, in any fixed coordinates. -/
def WDClassInjectiveStatement : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] (N : ℕ)
    (ν : WeilNorm W) (χ : W →* ℂˣ) (V : Type v) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (e : Matrix (Fin N) (Fin N) ℂ ≃ₐ[ℂ] Module.End ℂ V)
    (h : ∀ w, (χ w : ℂ) = (ν.norm w : ℂ)),
    Function.Injective (wdClass ν χ e h)

end Langlands.Endoscopy.Parameter
