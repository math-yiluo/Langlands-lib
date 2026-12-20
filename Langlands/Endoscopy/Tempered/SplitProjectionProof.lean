import Langlands.Endoscopy.Tempered.SplitProjectionStatement
import Langlands.Endoscopy.Tempered.SplitCentralizerProof
import Mathlib.Topology.Instances.Matrix

/-! # Projection and adjoint for the first subdiagonal -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix

namespace Triangular

variable {F : Type} [Field F] {b : Family} {n : ℕ}

private def upper (m : Mat b n F) : Mat b n F :=
  Matrix.of fun i j => if i < j then m i j else 0

private theorem upper_mem (m : lieSpace b n F) : upper m.val ∈ lieSpace b n F := by
  let sign (i : Index b n) : F := if b = .sp ∧ n ≤ i.val then -1 else 1
  have hentry (N : Mat b n F) (i j : Index b n) :
      (Nᵀ * gram b n F + gram b n F * N) j i.rev =
        N i j * sign i + sign j * N j.rev i.rev := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, gram, Matrix.of_apply,
      Fin.rev_injective.eq_iff, mul_ite, ite_mul, zero_mul, mul_zero]
    simp [sign]
  have hm : m.valᵀ * gram b n F + gram b n F * m.val = 0 := m.property
  change (upper m.val)ᵀ * gram b n F + gram b n F * upper m.val = 0
  ext j k
  have h := hentry (upper m.val) k.rev j
  have h' := hentry m.val k.rev j
  rw [Fin.rev_rev] at h h'
  have hlt : j.rev < k ↔ k.rev < j := by rw [← Fin.rev_lt_rev, Fin.rev_rev]
  rw [h, Matrix.zero_apply, upper, Matrix.of_apply, Matrix.of_apply]
  simp only [hlt]
  rw [hm, Matrix.zero_apply] at h'
  split <;> simp [← h']

private def project (b : Family) (n : ℕ) (F : Type)
    [Field F] [TopologicalSpace F] : lieSpace b n F →L[F] lieSpace b n F where
  toFun m := ⟨upper m.val, upper_mem m⟩
  map_add' m y := by
    apply Subtype.ext
    ext i j
    simp [upper, ite_add_ite]
  map_smul' a m := by
    apply Subtype.ext
    ext i j
    simp [upper]
  cont := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    exact (continuous_subtype_val.matrix_elem i j).if_const _ continuous_const

private theorem adj_mem (X m : lieSpace b n F) :
    X.val * m.val - m.val * X.val ∈ lieSpace b n F := by
  have h (u v : lieSpace b n F) :
      (u.val * v.val)ᵀ * gram b n F = gram b n F * (v.val * u.val) := by
    have hu : u.valᵀ * gram b n F = -(gram b n F * u.val) :=
      eq_neg_of_add_eq_zero_left u.property
    have hv : v.valᵀ * gram b n F = -(gram b n F * v.val) :=
      eq_neg_of_add_eq_zero_left v.property
    rw [Matrix.transpose_mul, mul_assoc, hu, mul_neg, ← mul_assoc, hv, neg_mul, neg_neg, mul_assoc]
  change (X.val * m.val - m.val * X.val)ᵀ * gram b n F +
    gram b n F * (X.val * m.val - m.val * X.val) = 0
  rw [Matrix.transpose_sub, sub_mul, mul_sub, h, h, sub_add_sub_cancel, sub_self]

private def adj (X : lieSpace b n F) : lieSpace b n F →ₗ[F] lieSpace b n F where
  toFun m := ⟨_, adj_mem X m⟩
  map_add' m y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, mul_add, add_mul]
    abel
  map_smul' a m := by
    apply Subtype.ext
    simp [smul_sub]

private theorem trace_congr {X : Mat b n F} (hX : Principal.Shift X)
    {u v : Mat b n F} (h : ∀ i j : Index b n, i.val = j.val + 1 → u j i = v j i) :
    Matrix.trace (X * u) = Matrix.trace (X * v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : X i j = 0
  · simp [hij]
  · rw [h _ _ ((hX _ _).mp hij)]

private theorem adj_trace (X m y : lieSpace b n F) :
    lieTrace b n F (adj X m) y = Matrix.trace (X.val * (m.val * y.val - y.val * m.val)) := by
  change Matrix.trace ((X.val * m.val - m.val * X.val) * y.val) = _
  rw [sub_mul, mul_sub, Matrix.trace_sub, Matrix.trace_sub, mul_assoc,
    mul_assoc m.val, ← mul_assoc X.val y.val, Matrix.trace_mul_comm (X.val * y.val)]

private theorem complement {X : Mat b n F} (hX : Principal.Shift X) (m y : Mat b n F) :
    Matrix.trace (X * (upper m * y - y * upper m)) =
      Matrix.trace (X * (m * (y - upper y) - (y - upper y) * m)) := by
  apply trace_congr hX
  intro i j hij
  simp only [Matrix.sub_apply, Matrix.mul_apply, upper, Matrix.of_apply]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : j < k
    · have hk : ¬ k < i := by rw [Fin.lt_def] at h ⊢; omega
      simp [h, hk]
    · have hk : k < i := by rw [Fin.lt_def] at h ⊢; omega
      simp [h, hk]
  · refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k < i
    · have hk : ¬ j < k := by rw [Fin.lt_def] at h ⊢; omega
      simp [h, hk]
    · have hk : j < k := by rw [Fin.lt_def] at h ⊢; omega
      simp [h, hk]

end Triangular

open Triangular in
/-- Projection of infinitesimal isometries onto the strictly upper directions. -/
theorem splitProjection : SplitProjectionStatement := by
  intro F _ _ _ b n c hc X hx β
  have hX : Principal.Shift X.val := hx.symm ▸ Principal.opposite_shift (b := b) c hc
  refine ⟨project b n F, adj X, fun _ _ _ => rfl, fun _ => rfl, ?_, adj_trace X, ?_, ?_, ?_, ?_⟩
  · intro m
    apply Subtype.ext
    ext i j
    by_cases hij : i < j <;> simp [project, upper, hij]
  · intro m y
    unfold β
    rw [adj_trace, adj_trace, ← Matrix.trace_neg, ← mul_neg, neg_sub]
  · intro m y
    unfold β
    rw [adj_trace, adj_trace]
    exact complement hX m.val y.val
  · intro m hm
    have hcomm : m.val * X.val = X.val * m.val :=
      (sub_eq_zero.mp (congrArg Subtype.val hm)).symm
    obtain ⟨a, ha⟩ := Principal.commute_poly hX m.val hcomm
    apply Subtype.ext
    ext i j
    change (if i < j then m.val i j else 0) = 0
    split
    · rename_i hij
      rw [Fin.lt_def] at hij
      rw [ha, Matrix.sum_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hz : (X.val ^ k.val) i j = 0 := by
        by_contra h
        have := (Principal.power hX k.val i j).mp h
        omega
      rw [Matrix.smul_apply, hz, smul_zero]
    · rfl
  · intro m hm
    change Matrix.trace (X.val * m.val) = 0
    rw [trace_congr hX (v := 0) ?_, mul_zero, Matrix.trace_zero]
    intro i j hij
    have h := congrArg (fun z : lieSpace b n F => z.val j i) hm
    change (if j < i then m.val j i else 0) = 0 at h
    rwa [ite_eq_left (show j < i from Fin.lt_def.mpr (by omega))] at h

end Langlands.Endoscopy.SplitBC
