import Langlands.Covering.KazhdanPatterson.KPMaximalRay
import Langlands.Representation.Tensor.Finite
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Closed unit disc bounds for tensor images -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial Function

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- Induction on vectors by removing one linear factor at a time. -/
def DiscInduction (A : Module.End ℂ W) : Prop :=
  ∀ P : W → Prop, P 0 → (∀ a : ℂ, ‖a‖ ≤ 1 → ∀ v, P (A v - a • v) → P v) → ∀ v, P v

theorem HasUnitDiscSpectrum.discInduction {A : Module.End ℂ W} (h : HasUnitDiscSpectrum A)
    (hp : ∃ p : ℂ[X], p.Monic ∧ aeval A p = 0) : DiscInduction A := by
  obtain ⟨p, hm, hp⟩ := hp
  intro P h0 hstep
  suffices ∀ s : Multiset ℂ, ∀ v, aeval A (s.map (X - C ·)).prod v = 0 → P v by
    intro v
    apply this p.roots
    rw [← (IsAlgClosed.splits p).eq_prod_roots_of_monic hm, hp]
    rfl
  intro s
  induction s using Multiset.induction_on with
  | empty => simpa using h0
  | cons a s ih =>
    intro v hv
    rw [Multiset.map_cons, Multiset.prod_cons] at hv
    by_cases ha : ‖a‖ ≤ 1
    · apply hstep a ha
      apply ih
      rw [mul_comm, map_mul, Module.End.mul_apply] at hv
      simpa only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply] using hv
    · apply ih
      by_contra hn
      apply ha (h a _ hn _)
      rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C,
        LinearMap.sub_apply, Module.algebraMap_end_apply, sub_eq_zero] at hv
      exact hv

/-- It suffices that every subspace closed under removing a disc factor contains
all vectors. For each forbidden eigenvalue use the subspace killed locally by
polynomials nonvanishing at that eigenvalue. -/
theorem unitDisc_of_submodules (A : Module.End ℂ W)
    (h : ∀ U : Submodule ℂ W,
      (∀ a : ℂ, ‖a‖ ≤ 1 → ∀ v, A v - a • v ∈ U → v ∈ U) → ∀ v, v ∈ U) :
    HasUnitDiscSpectrum A := by
  intro b v hv he
  by_contra hb
  let U : Submodule ℂ W :=
    { carrier := {x | ∃ p : ℂ[X], p.eval b ≠ 0 ∧ aeval A p x = 0}
      zero_mem' := ⟨1, by simp, by simp⟩
      add_mem' := by
        rintro x y ⟨p, hp, hx⟩ ⟨q, hq, hy⟩
        refine ⟨p * q, by rw [eval_mul]; exact mul_ne_zero hp hq, ?_⟩
        rw [map_add, show aeval A (p * q) x = 0 by
          rw [mul_comm, map_mul, Module.End.mul_apply, hx, map_zero],
          map_mul, Module.End.mul_apply, hy, map_zero, add_zero]
      smul_mem' := by
        rintro a x ⟨p, hp, hx⟩
        exact ⟨p, hp, by rw [map_smul, hx, smul_zero]⟩ }
  have hs : ∀ a : ℂ, ‖a‖ ≤ 1 → ∀ x, A x - a • x ∈ U → x ∈ U := by
    rintro a ha x ⟨p, hp, hx⟩
    refine ⟨p * (X - C a), ?_, ?_⟩
    · rw [eval_mul, eval_sub, eval_X, eval_C]
      exact mul_ne_zero hp (sub_ne_zero.mpr fun e => hb (e.symm ▸ ha))
    · rw [map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C,
        LinearMap.sub_apply, Module.algebraMap_end_apply]
      exact hx
  obtain ⟨p, hp, hx⟩ := h U hs v
  have hev : A.HasEigenvector b v := ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
  rw [Module.End.aeval_apply_of_hasEigenvector hev] at hx
  exact (smul_ne_zero hp hv) hx

section Multilinear

variable {ι : Type*} [DecidableEq ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] (T : ∀ i, Module.End ℂ (V i))

private theorem multilinear_mem_of_disc (A : Module.End ℂ W) (U : Submodule ℂ W)
    (hU : ∀ a : ℂ, ‖a‖ ≤ 1 → ∀ v, A v - a • v ∈ U → v ∈ U)
    (f : MultilinearMap ℂ V W) (hT : ∀ i, DiscInduction (T i))
    (s : Finset ι) (u : ∀ i, V i) (b : ℂ) (hb : ‖b‖ ≤ 1)
    (hf : ∀ v, A (f (s.piecewise v u)) - b • f (s.piecewise (fun i => T i (v i)) u) ∈ U) :
    ∀ v, f (s.piecewise v u) ∈ U := by
  induction s using Finset.induction_on generalizing u b with
  | empty =>
    intro v
    apply hU b hb
    simpa using hf v
  | @insert i s hi ih =>
    have he (v : ∀ j, V j) (x : V i) :
        (insert i s).piecewise (update v i x) u = update (s.piecewise v u) i x := by
      rw [Finset.piecewise_insert, update_self]
      congr 1
      exact s.piecewise_congr (fun j hj => update_of_ne (by rintro rfl; contradiction) ..)
        (fun _ _ => rfl)
    suffices ∀ x : V i, ∀ v, f (update (s.piecewise v u) i x) ∈ U by
      intro v
      rw [Finset.piecewise_insert]
      exact this _ _
    apply hT i
    · intro v
      rw [f.map_update_zero]
      exact U.zero_mem
    intro a ha x hx v
    rw [Finset.update_piecewise_of_notMem s _ _ hi]
    refine ih (update u i x) (b * a) (by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans ha) ?_ v
    intro w
    have hw := hf (update w i x)
    have he' : (fun j => T j (update w i x j)) = update (fun j => T j (w j)) i (T i x) := by
      funext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    rw [he, he', he] at hw
    have h' := U.smul_mem b (hx (fun j => T j (w j)))
    rw [f.map_update_sub, f.map_update_smul, smul_sub, smul_smul] at h'
    rw [← Finset.update_piecewise_of_notMem s _ _ hi, ← Finset.update_piecewise_of_notMem s _ _ hi]
    simpa only [sub_add_sub_cancel] using U.add_mem hw h'

variable [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]

theorem tensorImage_mem_of_disc (A : Module.End ℂ W) (U : Submodule ℂ W)
    (hU : ∀ a : ℂ, ‖a‖ ≤ 1 → ∀ v, A v - a • v ∈ U → v ∈ U)
    (ρ : ∀ i, Representation ℂ (G i) (V i)) (z : ∀ i, G i)
    (hT : ∀ i, DiscInduction (ρ i (z i))) (f : PiTensorProduct ℂ V →ₗ[ℂ] W)
    (hf : ∀ v, f (FiniteTensor.external ρ z v) = A (f v)) (v : PiTensorProduct ℂ V) : f v ∈ U := by
  induction v using PiTensorProduct.induction_on with
  | add v w hv hw => rw [map_add]; exact U.add_mem hv hw
  | smul_tprod b v =>
    rw [map_smul]
    apply U.smul_mem
    have hm := multilinear_mem_of_disc (fun i => ρ i (z i)) A U hU
      (f.compMultilinearMap (PiTensorProduct.tprod ℂ)) hT Finset.univ v 1 (by simp) (by
        intro w
        simp only [Finset.piecewise_univ, LinearMap.compMultilinearMap_apply, one_smul,
          ← hf, FiniteTensor.external_tprod, sub_self, U.zero_mem]) v
    simpa using hm

end Multilinear

end Langlands.KazhdanPatterson
