import Langlands.Endoscopy.Tempered.SkewImageStatement
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Lifting by induction on the finite set of positive degrees

The degrees of a matrix `z` are the integers `-(i + j)` for which `z` pairs
the eigenspaces `W i` and `W j` of `h` nontrivially under `B(u, v) = u ⬝ᵥ b *ᵥ v`.
The operator `z ↦ [h, z] - a • z` removes degree `a` and adds no new degree,
which drives a strong induction on a finite set of positive integers
containing the degrees. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix Module

namespace SkewImage

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b x h : Matrix ι ι F)

private abbrev W (i : ℤ) := Module.End.eigenspace h.mulVecLin (i : F)

private def degrees (z : Matrix ι ι F) : Set ℤ :=
  {d | ∃ i j : ℤ, -(i + j) = d ∧ ∃ u ∈ W h i, ∃ v ∈ W h j, u ⬝ᵥ b *ᵥ (z *ᵥ v) ≠ 0}

omit [DecidableEq ι] in
private theorem finite [CharZero F] (z : Matrix ι ι F) : (degrees b h z).Finite := by
  have hfin : Set.Finite {i : ℤ | Module.End.HasEigenvalue h.mulVecLin (i : F)} :=
    (Module.End.finite_hasEigenvalue h.mulVecLin).preimage Int.cast_injective.injOn
  apply ((hfin.prod hfin).image (fun ij => -(ij.1 + ij.2))).subset
  rintro _ ⟨i, j, rfl, u, hu, v, hv, hn⟩
  refine ⟨(i, j), ⟨?_, ?_⟩, rfl⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector ⟨hu, fun he => hn (by rw [he, zero_dotProduct])⟩
  · exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨hv, fun he => hn (by rw [he, mulVec_zero, mulVec_zero, dotProduct_zero])⟩

private theorem zero (hb : IsUnit b) (ht : (⨆ i, W h i) = ⊤)
    (z : Matrix ι ι F) (hz : ∀ d, d ∉ degrees b h z) : z = 0 := by
  have hzv (v : ι → F) : z *ᵥ v = 0 := by
    refine Submodule.iSup_induction (W h) (motive := fun w => z *ᵥ w = 0)
      (show v ∈ ⨆ i, W h i by rw [ht]; trivial) ?_ (mulVec_zero _) ?_
    · intro j w hw
      apply (mulVec_injective_iff_isUnit.mpr hb)
      rw [mulVec_zero, ← dotProduct_eq_zero_iff]
      intro u
      rw [dotProduct_comm]
      refine Submodule.iSup_induction (W h) (motive := fun a => a ⬝ᵥ b *ᵥ (z *ᵥ w) = 0)
        (show u ∈ ⨆ i, W h i by rw [ht]; trivial) ?_ (zero_dotProduct _) ?_
      · intro i a ha
        by_contra hn
        exact hz _ ⟨i, j, rfl, a, ha, w, hw, hn⟩
      · intro a a' ha ha'
        rw [add_dotProduct, ha, ha', zero_add]
    · intro w w' hw hw'
      rw [mulVec_add, hw, hw', zero_add]
  ext i j
  simpa using congrFun (hzv (Pi.single j 1)) i

private def shift (z : Matrix ι ι F) (a : ℤ) := h * z - z * h - (a : F) • z

private theorem skew (hh : hᵀ * b + b * h = 0) {z : Matrix ι ι F}
    (hz : zᵀ * b + b * z = 0) (a : ℤ) :
    (shift h z a)ᵀ * b + b * shift h z a = 0 := by
  have hh' := eq_neg_of_add_eq_zero_left hh
  have hz' := eq_neg_of_add_eq_zero_left hz
  simp only [shift, transpose_sub, transpose_mul, transpose_smul, sub_mul, mul_sub,
    smul_mul_assoc, mul_smul_comm, mul_assoc, hh', hz', mul_neg, smul_neg]
  rw [← mul_assoc zᵀ b, ← mul_assoc hᵀ b, hh', hz']
  simp only [mul_assoc, neg_mul]
  abel

omit [DecidableEq ι] in
private theorem smaller (hh : hᵀ * b + b * h = 0) (z : Matrix ι ι F) (a : ℤ) :
    ∀ d ∈ degrees b h (shift h z a), d ≠ a ∧ d ∈ degrees b h z := by
  rintro _ ⟨i, j, rfl, u, hu, v, hv, hn⟩
  have hi : h *ᵥ u = (i : F) • u := Module.End.mem_eigenspace_iff.mp hu
  have hj : h *ᵥ v = (j : F) • v := Module.End.mem_eigenspace_iff.mp hv
  have he : u ⬝ᵥ b *ᵥ (h *ᵥ (z *ᵥ v)) = -(i : F) * (u ⬝ᵥ b *ᵥ (z *ᵥ v)) := by
    rw [mulVec_mulVec, eq_neg_of_add_eq_zero_right hh, neg_mulVec, dotProduct_neg,
      ← mulVec_mulVec, dotProduct_transpose_mulVec, hi, dotProduct_smul,
      dotProduct_comm (b *ᵥ _), smul_eq_mul, neg_mul]
  have he' : u ⬝ᵥ b *ᵥ (shift h z a *ᵥ v) =
      ((↑(-(i + j) : ℤ) : F) - (a : F)) * (u ⬝ᵥ b *ᵥ (z *ᵥ v)) := by
    simp only [shift, sub_mulVec, smul_mulVec, ← mulVec_mulVec, hj, mulVec_smul, mulVec_sub,
      dotProduct_sub, dotProduct_smul, he, smul_eq_mul, Int.cast_neg, Int.cast_add]
    ring
  rw [he'] at hn
  exact ⟨fun h' => hn (by rw [h', sub_self, zero_mul]),
    i, j, rfl, u, hu, v, hv, right_ne_zero_of_mul hn⟩

private theorem lift [CharZero F] (hb : IsUnit b) (hh : hᵀ * b + b * h = 0)
    (ht : (⨆ i, W h i) = ⊤)
    (hl : ∀ d : ℤ, 0 < d → ∀ z : Matrix ι ι F,
      zᵀ * b + b * z = 0 → h * z - z * h = (d : F) • z →
      ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧ x * y - y * x = z)
    (s : Finset ℤ) (hs : ∀ d ∈ s, 0 < d)
    (z : Matrix ι ι F) (hz : zᵀ * b + b * z = 0) (hd : ∀ d ∈ degrees b h z, d ∈ s) :
    ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧ x * y - y * x = z := by
  induction s using Finset.strongInductionOn generalizing z with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · have he := zero b h hb ht z (fun d h' => Finset.notMem_empty _ (hd d h'))
      exact ⟨0, by simp, by simp [he]⟩
    by_cases hn : ∃ c ∈ s, c ≠ a
    · obtain ⟨c, hc, hca⟩ := hn
      have aux (e : ℤ) (he : e ∈ s) :
          ∃ y : Matrix ι ι F, yᵀ * b + b * y = 0 ∧ x * y - y * x = shift h z e := by
        refine ih (s.erase e) (Finset.erase_ssubset he) (fun d h' => hs d (Finset.mem_of_mem_erase h'))
          _ (skew b h hh hz e) ?_
        intro d h'
        obtain ⟨hne, hm⟩ := smaller b h hh z e d h'
        exact Finset.mem_erase.mpr ⟨hne, hd d hm⟩
      obtain ⟨u, hu, hxu⟩ := aux a ha
      obtain ⟨v, hv, hxv⟩ := aux c hc
      have hne : (c : F) - (a : F) ≠ 0 := sub_ne_zero.mpr (Int.cast_injective.ne hca)
      refine ⟨((c : F) - (a : F))⁻¹ • (u - v), ?_, ?_⟩
      · rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add,
          transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, hu, hv, sub_zero, smul_zero]
      · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, mul_sub, sub_mul,
          sub_sub_sub_comm, hxu, hxv]
        unfold shift
        rw [sub_sub_sub_cancel_left, ← sub_smul, inv_smul_smul₀ hne]
    · apply hl a (hs _ ha) z hz
      apply sub_eq_zero.mp
      exact zero b h hb ht (shift h z a) fun d h' =>
        let h'' := smaller b h hh z a d h'
        hn ⟨d, hd d h''.2, h''.1⟩

end SkewImage

open SkewImage in
theorem skewImage : SkewImageStatement := by
  intro F _ _ ι _ _ b x h hb hh W ht hl z hz hp
  have hf := finite b h z
  apply lift b x h hb hh ht hl hf.toFinset _ z hz (fun d hd => hf.mem_toFinset.mpr hd)
  intro d hd
  obtain ⟨i, j, rfl, u, hu, v, hv, hn⟩ := hf.mem_toFinset.mp hd
  by_contra! hle
  exact hn (hp i j (by omega) u hu v hv)

end Langlands.Endoscopy.Tempered
