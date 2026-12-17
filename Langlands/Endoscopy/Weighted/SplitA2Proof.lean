import Langlands.Endoscopy.Weighted.SplitA2

/-! # The splitting determinant and projected covolumes for split SL₃ -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplitA2

open GMFamily
open scoped RealInnerProductSpace

private theorem inner_a : ⟪a, a⟫ = 2 := by
  rw [PiLp.inner_apply]
  norm_num [a, Fin.sum_univ_succ]

private theorem inner_b : ⟪b, b⟫ = 2 := by
  rw [PiLp.inner_apply]
  norm_num [b, Fin.sum_univ_succ]

private theorem inner_ab : ⟪a, b⟫ = -1 := by
  norm_num [a, b, PiLp.inner_apply, Fin.sum_univ_succ]

private theorem independent : LinearIndependent ℝ ![a, b] := by
  apply (gramVolume_pos_iff _).mp
  change 0 < volT
  rw [volT_eq]
  positivity

private theorem diamond :
    ⊥ < A ∧ A < L ∧ ⊥ < B ∧ B < L ∧ flats.d L A B ≠ 0 := by
  have ha : ℝ ∙ a ≠ (⊥ : Submodule ℝ E) :=
    mt Submodule.span_singleton_eq_bot.mp (independent.ne_zero 0)
  have hb : ℝ ∙ b ≠ (⊥ : Submodule ℝ E) :=
    mt Submodule.span_singleton_eq_bot.mp (independent.ne_zero 1)
  have hd : Disjoint (ℝ ∙ a) (ℝ ∙ b) := by
    apply Disjoint.symm
    apply Submodule.disjoint_span_singleton_of_notMem
    rintro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h
    exact (linearIndependent_fin2.mp independent).2 c hc
  have hA : A ≤ L := A.property
  have hB : B ≤ L := B.property
  refine ⟨bot_lt_iff_ne_bot.mpr (fun h => ha (congrArg Subtype.val h)),
    lt_of_le_not_ge hA (fun h => hb (hd.symm.eq_bot_of_le (hB.trans h))),
    bot_lt_iff_ne_bot.mpr (fun h => hb (congrArg Subtype.val h)),
    lt_of_le_not_ge hB (fun h => ha (hd.eq_bot_of_le (hA.trans h))), ?_⟩
  rw [LeviSpaces.d_ne_zero_iff]
  refine ⟨hA, hB, ?_⟩
  simp only [flats, directionFlats_relative]
  exact ⟨hd, rfl⟩

private theorem line_basis {W : Submodule ℝ E} {x : E} (h : W = ℝ ∙ x) (hx : x ≠ 0) :
    ∃ u : Module.Basis (Fin 1) ℝ W, ∀ i, (u i : E) = x := by
  subst W
  refine ⟨(Module.Basis.singleton (Fin 1) ℝ).map
    (LinearEquiv.toSpanNonzeroSingleton ℝ E x hx), ?_⟩
  intro i
  simp

private theorem gram_one (v : Fin 1 → E) : gramVolume v = Real.sqrt ⟪v 0, v 0⟫ := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun i j => ⟪v i, v j⟫
  trans Real.sqrt M.det
  · unfold gramVolume
    congr 2
  rw [Matrix.det_fin_one]
  rfl

private theorem determinant (h : flats.d L A B ≠ 0) : flats.d L A B = Real.sqrt 3 / 2 := by
  have hA : flats.relative A = ℝ ∙ a := directionFlats_relative plane A
  have hB : flats.relative B = ℝ ∙ b := directionFlats_relative plane B
  obtain ⟨u, hu⟩ := line_basis hA (independent.ne_zero 0)
  obtain ⟨v, hv⟩ := line_basis hB (independent.ne_zero 1)
  have hvol := flats.d_mul_volumes h u v
  rw [← gramVolume_subtype (flats.relative A) u, ← gramVolume_subtype (flats.relative B) v,
    gram_one (fun i => (u i : E)), gram_one (fun j => (v j : E))] at hvol
  simp only [hu, hv, inner_a, inner_b] at hvol
  have hpair : Sum.elim (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) =
      ![a, b] ∘ (finSumFinEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2) := by
    funext i
    rcases i with i | i <;> fin_cases i <;> rfl
  rw [hpair, gramVolume_reindex, ← volT, volT_eq, mul_assoc, Real.mul_self_sqrt (by norm_num)] at hvol
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr hvol.symm

private theorem projected_volume {x y : E} (hx : x ∈ plane) (hy : y ∈ plane)
    (hxx : ⟪x, x⟫ = 2) (hyy : ⟪y, y⟫ = 2) (hxy : ⟪x, y⟫ = -1) :
    gramVolume ![((ℝ ∙ x)ᗮ ⊓ plane).starProjection y] = Real.sqrt (3 / 2) := by
  have hp : ((ℝ ∙ x)ᗮ ⊓ plane).starProjection y = y + (1 / 2 : ℝ) • x := by
    apply Submodule.eq_starProjection_of_mem_orthogonal
    · refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_,
        plane.add_mem hy (plane.smul_mem _ hx)⟩
      rw [inner_add_right, real_inner_smul_right, hxx, hxy]
      norm_num
    · rw [sub_add_eq_sub_sub, sub_self, zero_sub]
      have hx' : x ∈ ((ℝ ∙ x)ᗮ ⊓ plane)ᗮ :=
        Submodule.orthogonal_le inf_le_left
          ((ℝ ∙ x).le_orthogonal_orthogonal (Submodule.mem_span_singleton_self _))
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hx')
  rw [hp, gram_one, Matrix.cons_val_zero]
  have hyx : ⟪y, x⟫ = -1 := (real_inner_comm x y).trans hxy
  rw [inner_add_left, inner_add_right, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hxx, hyy, hxy, hyx]
  norm_num

/-- The proper Levi diamond has center index one, and only the ratio with the torus
volume in the numerator recovers it after multiplication by the determinant. -/
theorem computation : ComputationStatement := by
  obtain ⟨hA, hAL, hB, hBL, h⟩ := diamond
  have hi : (presentation.center L).relIndex (presentation.center A ⊓ presentation.center B) = 1 := by
    simp [center_eq]
  have hd := determinant h
  have ha : a ∈ plane := A.property (Submodule.mem_span_singleton_self a)
  have hb : b ∈ plane := B.property (Submodule.mem_span_singleton_self b)
  have hVA : volA = Real.sqrt (3 / 2) := projected_volume ha hb inner_a inner_b inner_ab
  have hVB : volB = Real.sqrt (3 / 2) :=
    projected_volume hb ha inner_b inner_a ((real_inner_comm a b).trans inner_ab)
  refine ⟨hA, hAL, hB, hBL, hi, hd, ?_, volT_eq, hVA, hVB, ?_, ?_⟩
  · simp [LeviSpaces.e, hi, hd]
  · rw [hd, volT_eq, hVA, hVB, Real.mul_self_sqrt (by norm_num), div_mul_eq_mul_div,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  · rw [hd, volT_eq, hVA, hVB, Real.mul_self_sqrt (by norm_num), div_eq_iff (by positivity)]
    ring

end Langlands.Endoscopy.Weighted.SplitA2
