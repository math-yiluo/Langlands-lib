import Langlands.Analysis.JointRayleighSelection

/-! # Selection under estimates on operator words -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.RayleighSystem

open Filter Topology
open scoped RealInnerProductSpace

variable {N ι V H W α : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : RayleighSystem N ι V H)

/-- Ordered product of operators, acting with the rightmost letter first. -/
def word (n : N) : List ι → Module.End ℝ V
  | [] => LinearMap.id
  | i :: w => (D.op i n).comp (word n w)

@[simp] theorem word_nil (n : N) (v : V) : D.word n [] v = v := rfl

@[simp] theorem word_cons (n : N) (v : V) (w : List ι) (i : ι) :
    D.word n (i :: w) v = D.op i n (D.word n w v) := rfl

theorem word_append (n : N) (v : V) (w t : List ι) :
    D.word n (w ++ t) v = D.word n w (D.word n t v) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp only [List.cons_append, word_cons, ih]

/-- Impose vanishing of one linear test on all operator words. -/
def wordKernel (R : N → V →ₗ[ℝ] W) : Filter (N × V) :=
  ⨅ w : List ι, comap (fun x : N × V => R x.1 (D.word x.1 w x.2)) (𝓝 0)

variable {D} {R : N → V →ₗ[ℝ] W} {L : Filter α} {x : α → N × V}

theorem tendsto_wordKernel : Tendsto x L (D.wordKernel R) ↔
    ∀ w, Tendsto (fun u => R (x u).1 (D.word (x u).1 w (x u).2)) L (𝓝 0) := by
  simp only [wordKernel, tendsto_iInf, tendsto_comap_iff, Function.comp_def]

private theorem shift_wordKernel {F : Filter (N × V)} (hle : F ≤ D.wordKernel R)
    (i : ι) (s r : ℝ) : Tendsto (D.shift i s r) F (D.wordKernel R) := by
  have h := tendsto_wordKernel.mp (tendsto_id.mono_right hle)
  apply tendsto_wordKernel.mpr
  intro w
  have ht := ((h w).add ((h (w ++ [i])).const_smul s)).const_smul r
  simpa only [shift, id_eq, word_append, word_cons, word_nil, map_add, map_smul,
    smul_zero, add_zero] using ht

variable (D)

/-- Commutator measured in the ambient space. -/
def commTest (i j : ι) (n : N) : V →ₗ[ℝ] H :=
  D.incl.comp ((D.op i n).comp (D.op j n) - (D.op j n).comp (D.op i n))

variable [Fintype ι]

/-- Error in the sum of squares equation at energy one. -/
def energyTest (n : N) : V →ₗ[ℝ] H :=
  D.incl.comp ((∑ i, (D.op i n).comp (D.op i n)) - LinearMap.id)

/-- Squared norm tending to one, parameter tending to its prescribed filter,
and linear tests for energy, commutators and an auxiliary map on every word. -/
def unitFilter (P : Filter N) (R : N → V →ₗ[ℝ] W) : Filter (N × V) :=
  comap Prod.fst P ⊓ comap (fun y : N × V => ‖D.incl y.2‖ ^ 2) (𝓝 1) ⊓
  D.wordKernel R ⊓ D.wordKernel D.energyTest ⊓ ⨅ i, ⨅ j, D.wordKernel (D.commTest i j)

variable {D} {P : Filter N}

theorem tendsto_unitFilter : Tendsto x L (D.unitFilter P R) ↔
    Tendsto (fun u => (x u).1) L P ∧ Tendsto (fun u => ‖D.incl (x u).2‖ ^ 2) L (𝓝 1) ∧
    Tendsto x L (D.wordKernel R) ∧ Tendsto x L (D.wordKernel D.energyTest) ∧
    ∀ i j, Tendsto x L (D.wordKernel (D.commTest i j)) := by
  simp only [unitFilter, tendsto_iInf, tendsto_inf, tendsto_comap_iff, Function.comp_def, and_assoc]

theorem stable_unitFilter (D : RayleighSystem N ι V H) (P : Filter N) (R : N → V →ₗ[ℝ] W) :
    D.Stable (D.unitFilter P R) := by
  intro F hle i s r hu
  obtain ⟨hP, _, hR, he, hc⟩ := tendsto_unitFilter.mp (tendsto_id.mono_right hle)
  exact tendsto_unitFilter.mpr ⟨hP, hu, shift_wordKernel (tendsto_id'.mp hR) i s r,
    shift_wordKernel (tendsto_id'.mp he) i s r,
    fun j k => shift_wordKernel (tendsto_id'.mp (hc j k)) i s r⟩

/-- Energy identity using symmetry in the induced pairing. -/
theorem energy_identity (D : RayleighSystem N ι V H) (n : N) (v : V) :
    ∑ i, ‖D.incl (D.op i n v)‖ ^ 2 = ‖D.incl v‖ ^ 2 + ⟪D.incl v, D.energyTest n v⟫ := by
  simp only [energyTest, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.id_apply, map_sub, map_sum, inner_sub_right, inner_sum,
    ← real_inner_self_eq_norm_sq, D.symm]
  abel

private theorem energy_le (D : RayleighSystem N ι V H) (n : N) (v : V) (i : ι) :
    ‖D.incl (D.op i n v)‖ ^ 2 ≤ ‖D.incl v‖ ^ 2 + ‖D.incl v‖ * ‖D.energyTest n v‖ := by
  have h : ‖D.incl (D.op i n v)‖ ^ 2 ≤ ∑ j, ‖D.incl (D.op j n v)‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖D.incl (D.op j n v)‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _)
  rw [energy_identity] at h
  exact h.trans (add_le_add_right (real_inner_le_norm _ _) _)

/-- Every fixed operator word has asymptotic squared norm at most one. -/
theorem eventually_word_sq_lt (hu : Tendsto (fun u => ‖D.incl (x u).2‖ ^ 2) L (𝓝 1))
    (he : Tendsto x L (D.wordKernel D.energyTest)) (w : List ι) {b : ℝ} (hb : 1 < b) :
    ∀ᶠ u in L, ‖D.incl (D.word (x u).1 w (x u).2)‖ ^ 2 < b := by
  induction w generalizing b with
  | nil => exact hu.eventually (gt_mem_nhds hb)
  | cons i w ih =>
    have ht := (tendsto_wordKernel.mp he w).norm
    rw [norm_zero] at ht
    have hb' : (0 : ℝ) < (b - 1) / 4 := by linarith
    filter_upwards [ih (b := (1+b)/2) (by linarith), ih (b := 4) (by norm_num),
      ht.eventually (gt_mem_nhds hb')] with u h₁ h₂ h₃
    let v := D.word (x u).1 w (x u).2
    have hv : ‖D.incl v‖ ≤ 2 := by change ‖D.incl v‖ ^ 2 < 4 at h₂; nlinarith
    change ‖D.energyTest (x u).1 v‖ < (b - 1) / 4 at h₃
    apply lt_of_le_of_lt (D.energy_le _ v i)
    change ‖D.incl v‖ ^ 2 < _ at h₁
    linarith [mul_le_mul_of_nonneg_right hv (norm_nonneg (D.energyTest (x u).1 v))]

theorem eventually_word_le_two (h : Tendsto x L (D.unitFilter P R)) (w : List ι) :
    ∀ᶠ u in L, ‖D.incl (D.word (x u).1 w (x u).2)‖ ≤ 2 := by
  obtain ⟨_, hu, _, he, _⟩ := tendsto_unitFilter.mp h
  filter_upwards [eventually_word_sq_lt hu he w (b := 4) (by norm_num)] with u h₁
  nlinarith

/-- A nontrivial unit filter yields joint approximate eigenvectors preserving
all the word tests on a finer nontrivial filter. -/
theorem select_unitFilter (D : RayleighSystem N ι V H) (P : Filter N) (R : N → V →ₗ[ℝ] W)
    [NeBot (D.unitFilter P R)] :
    ∃ (a : ι → ℝ) (G : Filter (N × V)), G.NeBot ∧ G ≤ D.unitFilter P R ∧
      ∀ i, Tendsto (D.defect i (a i)) G (𝓝 0) := by
  have ht := tendsto_id (α := N × V) (x := D.unitFilter P R)
  obtain ⟨_, hu, _, _, hc⟩ := tendsto_unitFilter.mp ht
  exact (D.stable_unitFilter P R).select_joint hu
    ⟨fun i => eventually_word_le_two ht [i], fun i => eventually_word_le_two ht [i,i],
      fun i j => eventually_word_le_two ht [i,i,j]⟩
    (fun i j => tendsto_wordKernel.mp (hc i j) [])

end Langlands.Analysis.RayleighSystem
