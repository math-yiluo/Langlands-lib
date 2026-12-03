import Langlands.Analysis.PolynomialExponentialLimitLoose

/-! # Uniqueness of polynomial exponential presentations

For a real vector space `V`, the functions `v ↦ P(v) e^{κ(v)}` with `P` a polynomial function and
`κ` a real-linear map `V → ℂ` are linearly independent across distinct exponents `κ`: a finite sum
`∑_{κ ∈ K} R_κ e^{κ}` with pairwise distinct exponents vanishes identically only if every `R_κ`
does (`eq_zero_of_sum_eq_zero`). Consequently the exponents with a nonzero coefficient in a
presentation with distinct exponents are determined by the function. This gives:

* `IsPolyExpWithin.exists_reduced`: a function in `PE_{≤ l}(A)` has a presentation with distinct
  exponents in `A`, nonzero coefficients and the same bound `l`;
* `IsPolyExpWithin.mem_of_reduced`: the exponents of such a presentation belong to every set `B`
  with `f ∈ PE_{≤ l'}(B)`;
* `IsPolyExpWithin.iInter`: `f ∈ PE_{≤ l}(A_i)` for every `i` implies `f ∈ PE_{≤ l}(⋂ᵢ A_i)`;
* `isPolyExpWithin_of_fintype_sum`: a sum `∑_{s ∈ σ} Q_s e^{κ_s}` with `deg Q_s ≤ d` lies in
  `PE_{≤ |σ| (d + 1)}` of the exponents `κ_s`. -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

open Langlands.Global (polynomialFunctions)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Linear independence of polynomial exponentials.** If `∑_{κ ∈ K} R_κ(v) e^{κ(v)} = 0` for
every `v`, with `K` a finite set of real-linear maps `V → ℂ` and polynomial functions `R_κ`, then
every `R_κ`, `κ ∈ K`, vanishes identically. -/
theorem eq_zero_of_sum_eq_zero {M : ℕ} (K : Finset (V →ₗ[ℝ] ℂ)) (R : (V →ₗ[ℝ] ℂ) → V → ℂ)
    (hR : ∀ κ ∈ K, R κ ∈ polynomialFunctions V M)
    (h : ∀ v, ∑ κ ∈ K, R κ v * Complex.exp (κ v) = 0) : ∀ κ ∈ K, ∀ v, R κ v = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_separating K
  intro κ hκ x
  have hq : ∀ κ' : V →ₗ[ℝ] ℂ, ∃ q : ℂ[X], κ' ∈ K → ∀ t : ℝ, R κ' (x + t • w) = q.eval (t : ℂ) :=
    fun κ' => if hκ' : κ' ∈ K then
      (exists_line_poly (hR κ' hκ') x w).imp fun q hq _ => hq.2
    else ⟨0, fun h' => absurd h' hκ'⟩
  choose q hq using hq
  have hev : ∀ t : ℝ, ev K (fun κ' => κ' w) (fun κ' => C (Complex.exp (κ' x)) * q κ') t = 0 := by
    intro t
    rw [← h (x + t • w)]
    unfold ev
    refine Finset.sum_congr rfl fun κ' hκ' => ?_
    rw [hq κ' hκ' t, eval_mul, eval_C, map_add, map_smul, Complex.real_smul, Complex.exp_add,
      mul_comm (t : ℂ) (κ' w)]
    ring
  have hinj : Set.InjOn (fun κ' : V →ₗ[ℝ] ℂ => κ' w) K :=
    fun a ha b hb hab => hw a ha b hb hab
  have h0 := ev_eq_zero_of_forall K (fun κ' => κ' w) hinj _ hev κ hκ
  have hq0 : q κ = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd (C_eq_zero.mp h1) (Complex.exp_ne_zero _)
    · exact h1
  have := hq κ hκ 0
  rw [zero_smul, add_zero] at this
  rw [this, hq0, eval_zero]

end Langlands.Analysis.PolyExpLimit

namespace Langlands.Analysis

open Langlands.Global (polynomialFunctions)
open PolyExpLimit

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Reduced presentations.** A function in `PE_{≤ l}(A)` is a sum `∑_{κ ∈ K} R_κ e^{κ}` over a
finite set `K ⊆ A` of distinct exponents, with `deg R_κ ≤ D_κ`, `∑_{κ ∈ K} (D_κ + 1) ≤ l`, and
no `R_κ` identically zero. -/
theorem IsPolyExpWithin.exists_reduced {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) :
    ∃ (K : Finset (V →ₗ[ℝ] ℂ)) (D : (V →ₗ[ℝ] ℂ) → ℕ) (R : (V →ₗ[ℝ] ℂ) → V → ℂ),
      (∀ κ ∈ K, κ ∈ A) ∧ (∀ κ ∈ K, R κ ∈ polynomialFunctions V (D κ)) ∧
        ∑ κ ∈ K, (D κ + 1) ≤ l ∧ (∀ v, f v = ∑ κ ∈ K, R κ v * Complex.exp (κ v)) ∧
          ∀ κ ∈ K, ∃ v, R κ v ≠ 0 := by
  classical
  obtain ⟨m, lam, d, P, hlam, hP, hd, hfv⟩ := hf
  set K₀ : Finset (V →ₗ[ℝ] ℂ) := Finset.univ.image lam
  set fib : (V →ₗ[ℝ] ℂ) → Finset (Fin m) := fun κ => Finset.univ.filter fun k => lam k = κ
  set R : (V →ₗ[ℝ] ℂ) → V → ℂ := fun κ => ∑ k ∈ fib κ, P k
  set D : (V →ₗ[ℝ] ℂ) → ℕ := fun κ => (fib κ).sup d
  have hR : ∀ κ, R κ ∈ polynomialFunctions V (D κ) := fun κ =>
    Submodule.sum_mem _ fun k hk => pol_mono (Finset.le_sup (f := d) hk) (hP k)
  have hsum : ∀ v, f v = ∑ κ ∈ K₀, R κ v * Complex.exp (κ v) := by
    intro v
    rw [hfv v, ← Finset.sum_fiberwise_of_maps_to (g := lam) (t := K₀)
      (fun k _ => Finset.mem_image_of_mem lam (Finset.mem_univ k))]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [R, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(Finset.mem_filter.mp hk).2]
  have hcount : ∑ κ ∈ K₀, (D κ + 1) ≤ l := by
    refine le_trans ?_ hd
    rw [← Finset.sum_fiberwise_of_maps_to (g := lam) (t := K₀)
      (fun k _ => Finset.mem_image_of_mem lam (Finset.mem_univ k))]
    refine Finset.sum_le_sum fun κ hκ => ?_
    obtain ⟨k₀, -, hk₀⟩ := Finset.mem_image.mp hκ
    have hne : (fib κ).Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
    obtain ⟨k₁, hk₁, hD⟩ := Finset.exists_mem_eq_sup _ hne d
    show (fib κ).sup d + 1 ≤ ∑ k ∈ fib κ, (d k + 1)
    rw [hD]
    exact Finset.single_le_sum (f := fun k => d k + 1) (fun _ _ => Nat.zero_le _) hk₁
  refine ⟨K₀.filter fun κ => ∃ v, R κ v ≠ 0, D, R, fun κ hκ => ?_, fun κ _ => hR κ,
    (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hcount, fun v => ?_,
    fun κ hκ => (Finset.mem_filter.mp hκ).2⟩
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hκ).1
    exact hlam k
  · rw [hsum v, Finset.sum_filter_of_ne]
    intro κ _ hκ
    exact ⟨v, left_ne_zero_of_mul hκ⟩

/-- **Exponents of a reduced presentation are intrinsic.** If `f = ∑_{κ ∈ K} R_κ e^{κ}` with
polynomial functions `R_κ`, none identically zero, and `f ∈ PE_{≤ l}(B)`, then `K ⊆ B`. -/
theorem IsPolyExpWithin.mem_of_reduced {K : Finset (V →ₗ[ℝ] ℂ)} {M : ℕ}
    {R : (V →ₗ[ℝ] ℂ) → V → ℂ} (hR : ∀ κ ∈ K, R κ ∈ polynomialFunctions V M)
    (hne : ∀ κ ∈ K, ∃ v, R κ v ≠ 0) {B : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin B l f) (hfR : ∀ v, f v = ∑ κ ∈ K, R κ v * Complex.exp (κ v)) :
    ∀ κ ∈ K, κ ∈ B := by
  classical
  obtain ⟨m, lam, d, P, hlam, hP, -, hfv⟩ := hf
  set K' : Finset (V →ₗ[ℝ] ℂ) := Finset.univ.image lam ∪ K
  set fib : (V →ₗ[ℝ] ℂ) → Finset (Fin m) := fun κ => Finset.univ.filter fun k => lam k = κ
  set N : ℕ := M + ∑ k, d k
  set R' : (V →ₗ[ℝ] ℂ) → V → ℂ := fun κ => (if κ ∈ K then R κ else 0) - ∑ k ∈ fib κ, P k
  have hR' : ∀ κ ∈ K', R' κ ∈ polynomialFunctions V N := by
    intro κ _
    refine sub_mem ?_ (Submodule.sum_mem _ fun k _ => pol_mono ?_ (hP k))
    · split_ifs with h
      · exact pol_mono (Nat.le_add_right _ _) (hR κ h)
      · exact zero_mem _
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
        (Nat.le_add_left _ _)
  have hzero : ∀ v, ∑ κ ∈ K', R' κ v * Complex.exp (κ v) = 0 := by
    intro v
    have h1 : ∑ κ ∈ K', (if κ ∈ K then R κ else 0) v * Complex.exp (κ v) = f v := by
      rw [hfR v]
      refine (Finset.sum_subset Finset.subset_union_right fun κ _ hκ => ?_).symm.trans
        (Finset.sum_congr rfl fun κ hκ => ?_)
      · simp [hκ]
      · simp [hκ]
    have h2 : ∑ κ ∈ K', (∑ k ∈ fib κ, P k) v * Complex.exp (κ v) = f v := by
      rw [hfv v, ← Finset.sum_fiberwise_of_maps_to (g := lam) (t := K')
        (fun k _ => Finset.mem_union_left _ (Finset.mem_image_of_mem lam (Finset.mem_univ k)))]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [Finset.sum_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    simp only [R', Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_self]
  have hvan := eq_zero_of_sum_eq_zero K' R' hR' hzero
  intro κ hκ
  by_contra hκB
  have hfib : fib κ = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr fun k _ hk => hκB (hk ▸ hlam k)
  obtain ⟨v, hv⟩ := hne κ hκ
  apply hv
  have := hvan κ (Finset.mem_union_right _ hκ) v
  simpa [R', hκ, hfib] using this

/-- **Intersections of exponent sets.** If `f ∈ PE_{≤ l}(A_i)` for every `i` of a nonempty
index type, then `f ∈ PE_{≤ l}(⋂ᵢ A_i)`. -/
theorem IsPolyExpWithin.iInter {ι : Sort*} [Nonempty ι] {A : ι → Set (V →ₗ[ℝ] ℂ)} {l : ℕ}
    {f : V → ℂ} (hf : ∀ i, IsPolyExpWithin (A i) l f) : IsPolyExpWithin (⋂ i, A i) l f := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨K, D, R, -, hR, hD, hfR, hne⟩ := (hf i₀).exists_reduced
  have hR' : ∀ κ ∈ K, R κ ∈ polynomialFunctions V (∑ κ ∈ K, D κ) := fun κ hκ =>
    pol_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hκ) (hR κ hκ)
  exact isPolyExpWithin_of_finset K D R
    (fun κ hκ => Set.mem_iInter.mpr fun i => (hf i).mem_of_reduced hR' hne hfR κ hκ) hR hD hfR

/-- A sum `∑_{s ∈ σ} Q_s e^{κ_s}` over a finite type `σ` with every `Q_s` a polynomial function of
degree at most `d` lies in `PE_{≤ |σ| (d + 1)}` of the set of exponents `κ_s`. -/
theorem isPolyExpWithin_of_fintype_sum {σ : Type*} [Fintype σ] (κ : σ → V →ₗ[ℝ] ℂ) (d : ℕ)
    (Q : σ → V → ℂ) (hQ : ∀ s, Q s ∈ polynomialFunctions V d) {f : V → ℂ}
    (hf : ∀ v, f v = ∑ s, Q s v * Complex.exp (κ s v)) :
    IsPolyExpWithin (Set.range κ) (Fintype.card σ * (d + 1)) f := by
  let e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, fun k => κ (e.symm k), fun _ => d, fun k => Q (e.symm k),
    fun k => ⟨_, rfl⟩, fun k => hQ _, by simp, fun v => ?_⟩
  rw [hf v]
  exact (Equiv.sum_comp e.symm (fun s => Q s v * Complex.exp (κ s v))).symm

end Langlands.Analysis
