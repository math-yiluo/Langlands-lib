import Langlands.Analysis.RayleighWordFilter
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Evaluation of operator products at a joint approximate eigenvector -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Analysis.RayleighSystem

open Filter Topology

variable {N ι V H W : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (D : RayleighSystem N ι V H)

/-- The family `u` acts like `b` times the varying vector, with error tending
to zero in the ambient space even after application of any fixed operator word. -/
def HasValue (F : Filter (N × V)) (u : N × V → V) (b : ℝ) : Prop :=
  ∀ w, Tendsto (fun x => D.incl (D.word x.1 w (u x - b • x.2))) F (𝓝 0)

variable {D} {F : Filter (N × V)} {u v : N × V → V} {a b : ℝ}

namespace HasValue

theorem self (D : RayleighSystem N ι V H) (F : Filter (N × V)) : D.HasValue F Prod.snd 1 := by
  intro w
  simp [tendsto_const_nhds]

theorem zero (D : RayleighSystem N ι V H) (F : Filter (N × V)) :
    D.HasValue F (fun _ => 0) 0 := by
  intro w
  simp [tendsto_const_nhds]

theorem smul (h : D.HasValue F u b) (c : ℝ) :
    D.HasValue F (fun x => c • u x) (c * b) := by
  intro w
  simpa only [mul_smul, ← smul_sub, map_smul, smul_zero] using (h w).const_smul c

theorem sum {κ : Type*} (s : Finset κ) {f : κ → N × V → V} {g : κ → ℝ}
    (h : ∀ i ∈ s, D.HasValue F (f i) (g i)) :
    D.HasValue F (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, g i) := by
  intro w
  simpa only [Finset.sum_smul, ← Finset.sum_sub_distrib, map_sum, Finset.sum_const_zero] using
    tendsto_finsetSum s (fun i hi => h i hi w)

/-- A new letter multiplies the value by the corresponding eigenvalue. -/
theorem op {i : ι} (h : D.HasValue F u b)
    (hi : D.HasValue F (fun x => D.op i x.1 x.2) a) :
    D.HasValue F (fun x => D.op i x.1 (u x)) (a * b) := by
  intro w
  have ht := (h (w ++ [i])).add ((hi w).const_smul b)
  rw [smul_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards with x
  simp only [word_append, word_cons, word_nil, map_sub, map_smul]
  module

theorem tendsto_norm (h : D.HasValue F u b)
    (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1)) :
    Tendsto (fun x => ‖D.incl (u x)‖) F (𝓝 |b|) := by
  have hv : Tendsto (fun x => ‖D.incl x.2‖) F (𝓝 1) := by
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hu.sqrt
  have he : Tendsto (fun x => dist ‖D.incl (u x)‖ ‖b • D.incl x.2‖) F (𝓝 0) := by
    have ht := (h []).norm
    simp only [word_nil, map_sub, map_smul, norm_zero] at ht
    exact squeeze_zero (fun _ => dist_nonneg) (fun x => by
      rw [Real.dist_eq]; exact abs_norm_sub_norm_le _ _) ht
  apply (tendsto_iff_of_dist he).mpr
  simpa only [norm_smul, Real.norm_eq_abs, mul_one] using hv.const_mul |b|

theorem eq_zero [F.NeBot] (h : D.HasValue F u b)
    (hu : Tendsto (fun x => ‖D.incl x.2‖ ^ 2) F (𝓝 1))
    (hz : Tendsto (fun x => D.incl (u x)) F (𝓝 0)) : b = 0 := by
  exact abs_eq_zero.mp (tendsto_nhds_unique (h.tendsto_norm hu) (by simpa using hz.norm))

end HasValue

variable [Fintype ι] {P : Filter N} {R : N → V →ₗ[ℝ] W}

/-- At a joint approximate eigenvector every single defect tends to zero
after each fixed word. -/
theorem hasValue_of_defect (hle : F ≤ D.unitFilter P R) {i : ι} (hd : Tendsto (D.defect i a) F (𝓝 0)) :
    D.HasValue F (fun x => D.op i x.1 x.2) a := by
  intro w
  induction w with
  | nil => exact hd
  | cons j w ih =>
    have ht := tendsto_id.mono_right hle
    refine D.tendsto_op_zero (n := Prod.fst) (v := fun x => D.word x.1 w (D.op i x.1 x.2 - a • x.2))
      j ih ⟨2 + |a| * 2, ?_⟩
    filter_upwards [eventually_word_le_two ht (j :: j :: (w ++ [i])),
      eventually_word_le_two ht (j :: j :: w)] with x hy hx
    simp only [id_eq, word_cons, word_append, word_nil, map_sub, map_smul] at hy hx ⊢
    apply (norm_sub_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs]
    exact add_le_add hy (mul_le_mul_of_nonneg_left hx (abs_nonneg _))

/-- Select joint approximate eigenvalues on the unit sphere, with convergence
of the error after further products of the operators. -/
theorem select_wordValues (D : RayleighSystem N ι V H) (P : Filter N) (R : N → V →ₗ[ℝ] W)
    [NeBot (D.unitFilter P R)] :
    ∃ (a : ι → ℝ) (G : Filter (N × V)), G.NeBot ∧ G ≤ D.unitFilter P R ∧
      (∑ i, a i ^ 2) = 1 ∧ ∀ i, D.HasValue G (fun x => D.op i x.1 x.2) (a i) := by
  obtain ⟨a, G, hG, hle, ha⟩ := D.select_unitFilter P R
  have hv := fun i => hasValue_of_defect hle (ha i)
  refine ⟨a, G, hG, hle, ?_, hv⟩
  obtain ⟨_, hu, _, he, _⟩ := tendsto_unitFilter.mp (tendsto_id.mono_right hle)
  have hs := HasValue.sum Finset.univ (fun i _ => (hv i).op (hv i))
  have ht := hs []
  have hz := tendsto_wordKernel.mp he []
  simp only [id_eq, word_nil, energyTest, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.id_apply] at hz
  have hsub := hz.sub ht
  rw [sub_zero] at hsub
  let c := (∑ i, a i ^ 2) - 1
  have hc : Tendsto (fun x => D.incl (c • x.2)) G (𝓝 0) := by
    apply hsub.congr'
    filter_upwards with x
    simp only [word_nil, c, sq, sub_smul, one_smul, map_sub, map_smul]
    abel
  exact sub_eq_zero.mp (show c = 0 by
    simpa only [mul_one] using ((HasValue.self D G).smul c).eq_zero hu hc)

/-- Evaluate traces of powers of an operator matrix whose entries are fixed
real linear combinations of the family. Multiplication in the operator ring
need not commute. -/
theorem hasValue_trace_pow {κ A : Type*} [Fintype κ] [DecidableEq κ] [Ring A] [Module A V]
    {a : ι → ℝ} (ha : ∀ i, D.HasValue F (fun x => D.op i x.1 x.2) (a i))
    (M : N → Matrix κ κ A) (B : Matrix κ κ ℝ) (c : κ → κ → ι → ℝ)
    (hM : ∀ n p q v, M n p q • v = ∑ i, c p q i • D.op i n v)
    (hB : ∀ p q, B p q = ∑ i, c p q i * a i) (m : ℕ) :
    D.HasValue F (fun x => (M x.1 ^ m).trace • x.2) (B ^ m).trace := by
  have h : ∀ p q, D.HasValue F (fun x => (M x.1 ^ m) p q • x.2) ((B ^ m) p q) := by
    induction m with
    | zero =>
      intro p q
      by_cases hp : p = q
      · subst q
        simpa using HasValue.self D F
      · simpa [Matrix.one_apply_ne hp] using HasValue.zero D F
    | succ m ih =>
      intro p q
      simp only [pow_succ', Matrix.mul_apply, Finset.sum_smul, mul_smul, hM, hB,
        Finset.sum_mul, mul_assoc]
      exact HasValue.sum Finset.univ fun k _ => HasValue.sum Finset.univ fun i _ =>
        ((ih k q).op (ha i)).smul (c p k i)
  simp only [Matrix.trace, Matrix.diag, Finset.sum_smul]
  exact HasValue.sum Finset.univ fun i _ => h i i

end Langlands.Analysis.RayleighSystem
