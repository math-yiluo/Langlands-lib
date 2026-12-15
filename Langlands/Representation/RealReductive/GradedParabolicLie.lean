import Langlands.Representation.RealReductive.InvariantRealGrading

/-! # Nonnegative and positive parts of a real adjoint grading -/

noncomputable section
set_option autoImplicit false
open Module

namespace Langlands.RealReductive.RealGrading

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "D" => LieAlgebra.ad ℂ L

/-- The strictly positive eigenspaces of the adjoint action, summed inside the Lie algebra. -/
def positivePart (T : L) : Submodule ℂ L :=
  ⨆ c : {c : ℝ // 0 < c}, ((D) T).eigenspace (c.val : ℂ)

theorem positivePart_le (T : L) : positivePart T ≤ nonnegativePart ((D) T) :=
  iSup_le fun c => le_iSup (fun b : {b : ℝ // 0 ≤ b} => ((D) T).eigenspace (b.val : ℂ))
    ⟨c.val, c.property.le⟩

theorem nonnegativePart_eq (T : L) :
    nonnegativePart ((D) T) = LinearMap.ker ((D) T) ⊔ positivePart T := by
  have h0 : LinearMap.ker ((D) T) = ((D) T).eigenspace ((0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_zero, Module.End.eigenspace_zero]
  rw [h0]
  refine le_antisymm (iSup_le fun c => ?_) (sup_le (le_iSup
    (fun b : {b : ℝ // 0 ≤ b} => ((D) T).eigenspace (b.val : ℂ)) ⟨0, le_rfl⟩) (positivePart_le T))
  rcases eq_or_lt_of_le c.property with h | h
  · rw [← h]; exact le_sup_left
  · exact le_sup_of_le_right (le_iSup
      (fun b : {b : ℝ // 0 < b} => ((D) T).eigenspace (b.val : ℂ)) ⟨c.val, h⟩)

theorem disjoint_ker_positivePart (T : L) : Disjoint (LinearMap.ker ((D) T)) (positivePart T) := by
  rw [← Module.End.eigenspace_zero]
  exact (Module.End.eigenspaces_iSupIndep ((D) T) 0).mono_right (iSup_le fun c =>
    le_iSup₂_of_le (c.val : ℂ) (Complex.ofReal_ne_zero.mpr c.property.ne') le_rfl)

theorem disjoint_positivePart_nonnegativePart_neg (T : L) :
    Disjoint (positivePart T) (nonnegativePart ((D) (-T))) := by
  let s := {z : ℂ | 0 < z.re}
  have hd := (Module.End.eigenspaces_iSupIndep ((D) T)).disjoint_biSup_biSup
    (disjoint_compl_right (a := s))
  refine hd.mono (iSup_le fun c => le_iSup₂_of_le (c.val : ℂ) ?_ le_rfl)
    (iSup_le fun c => le_iSup₂_of_le (-(c.val : ℂ)) ?_ ?_)
  · exact c.property
  · change ¬ 0 < (-(c.val : ℂ)).re
    simpa using c.property
  · intro X hx
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, neg_lie, neg_eq_iff_eq_neg] at hx
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, neg_smul, hx]

theorem ad_mem_positivePart {T X : L} (hx : X ∈ nonnegativePart ((D) T)) :
    ⁅T, X⁆ ∈ positivePart T := by
  rw [nonnegativePart_eq, Submodule.mem_sup] at hx
  obtain ⟨A, ha, B, hb, rfl⟩ := hx
  rw [lie_add, show ⁅T, A⁆ = 0 from ha, zero_add]
  unfold positivePart at hb
  induction hb using Submodule.iSup_induction' with
  | mem c X hx =>
    rw [← LieAlgebra.ad_apply (R := ℂ), Module.End.mem_eigenspace_iff.mp hx]
    exact (positivePart T).smul_mem _ (Submodule.mem_iSup_of_mem c hx)
  | zero => rw [lie_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb

private theorem bracket_parts {p q : ℝ → Prop} (h : ∀ a b, p a → q b → q (a + b))
    {T X Y : L} (hx : X ∈ ⨆ c : {c // p c}, ((D) T).eigenspace (c.val : ℂ))
    (hy : Y ∈ ⨆ c : {c // q c}, ((D) T).eigenspace (c.val : ℂ)) :
    ⁅X, Y⁆ ∈ ⨆ c : {c // q c}, ((D) T).eigenspace (c.val : ℂ) := by
  induction hx using Submodule.iSup_induction' with
  | mem a X hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b Y hy =>
      apply Submodule.mem_iSup_of_mem (⟨a.val + b.val, h _ _ a.property b.property⟩ : {c // q c})
      rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx hy ⊢
      rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Complex.ofReal_add, add_smul]
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb

/-- The sum of nonnegative real eigenspaces as a Lie subalgebra. -/
def nonnegativeLie (T : L) : LieSubalgebra ℂ L where
  toSubmodule := nonnegativePart ((D) T)
  lie_mem' := fun hx hy => bracket_parts (p := (0 ≤ ·)) (q := (0 ≤ ·))
    (fun _ _ => add_nonneg) hx hy

theorem lie_mem_positivePart {T X Y : L} (hx : X ∈ nonnegativeLie T) (hy : Y ∈ positivePart T) :
    ⁅X, Y⁆ ∈ positivePart T :=
  bracket_parts (p := (0 ≤ ·)) (q := (0 < ·)) (fun _ _ => add_pos_of_nonneg_of_pos) hx hy

theorem mem_nonnegativeLie_self (T : L) : T ∈ nonnegativeLie T := by
  change T ∈ nonnegativePart _
  rw [nonnegativePart_eq]
  exact Submodule.mem_sup_left (show ⁅T, T⁆ = 0 from lie_self T)

theorem map_part (p : ℝ → Prop) (T : L) (e : L ≃ₗ⁅ℂ⁆ L) (he : e T = T)
    {X : L} (hx : X ∈ ⨆ c : {c // p c}, ((D) T).eigenspace (c.val : ℂ)) :
    e X ∈ ⨆ c : {c // p c}, ((D) T).eigenspace (c.val : ℂ) := by
  induction hx using Submodule.iSup_induction' with
  | mem a X hx =>
    apply Submodule.mem_iSup_of_mem a
    rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply] at hx ⊢
    simpa only [LieEquiv.map_lie, he, map_smul] using congrArg e hx
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

theorem map_mem_nonnegativeLie_iff (T : L) (e : L ≃ₗ⁅ℂ⁆ L) (he : e T = T) (X : L) :
    e X ∈ nonnegativeLie T ↔ X ∈ nonnegativeLie T := by
  refine ⟨fun h => ?_, map_part (0 ≤ ·) T e he⟩
  have hu := map_part (0 ≤ ·) T e.symm (e.symm_apply_eq.mpr he.symm) h
  rwa [e.symm_apply_apply] at hu

end Langlands.RealReductive.RealGrading
