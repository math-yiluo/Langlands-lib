import Langlands.Endoscopy.Classical.TitsEvenFull
import Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof
import Langlands.Endoscopy.Classical.EvenOrthogonalParabolicComponentProof

/-! # The full even orthogonal group in matrix coordinates -/

noncomputable section

namespace Langlands.Endoscopy.ClassicalTits.Even

open EvenOrthogonal (full epsilon StandardFlag Cuts)
open EvenOrthogonal.MatrixModel
open EvenOrthogonal.MatrixModel.Comparison
open SelfDualBlocks
open scoped _root_.Matrix Langlands.PadicField.CanonicalLocalField

universe u

variable {F : Type u} [Field F] {m : ℕ} {d : Fˣ}

section Coordinates

variable [NeZero (2 : F)]

private theorem mem_fullPoints_iff (x : GeneralLinear (SplitBC.size .sp (m + 1)) F) :
    x ∈ fullPoints m d ↔ x.valᵀ * (gramUnit m d).val * x.val = (gramUnit m d).val := Iff.rfl

/-- Reindexing the matrix of an isometry identifies the two full orthogonal groups. -/
theorem exists_fullEquiv (m : ℕ) (d : Fˣ) :
    ∃ e : full m d ≃* fullPoints m d, ∀ g, (e g).val = rep m d g := by
  have hmem (g : full m d) : rep m d g ∈ fullPoints m d := by
    rw [mem_fullPoints_iff, rep_transpose_mul_mul, gram_preserved, ← gramUnit_eq]
  let f := (rep m d).codRestrict (fullPoints m d) hmem
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [mem_fullPoints_iff] at hx
    let B := Matrix.reindex (coordEquiv m).symm (coordEquiv m).symm x.val
    have hB : x.val = Matrix.reindex (coordEquiv m) (coordEquiv m) B := by simp [B]
    have hu : IsUnit B :=
      ⟨Units.map (Matrix.reindexAlgEquiv F F (coordEquiv m).symm).toRingEquiv.toMonoidHom x, rfl⟩
    have hform : Bᵀ * EvenOrthogonal.gram m d * B = EvenOrthogonal.gram m d := by
      apply (Matrix.reindex (coordEquiv m) (coordEquiv m)).injective
      rw [hB, gramUnit_eq] at hx
      simpa only [Matrix.reindex_apply, Matrix.transpose_submatrix,
        Matrix.submatrix_mul_equiv] using hx
    obtain ⟨g, hg⟩ := realize hu hform
    refine ⟨g, Subtype.ext (Units.ext ?_)⟩
    change (rep m d g).val = x.val
    rw [coe_rep, hg, ← hB]
  exact ⟨MulEquiv.ofBijective f ⟨fun _ _ h => rep_injective (congrArg Subtype.val h), hsurj⟩,
    fun _ => rfl⟩

omit [NeZero (2 : F)] in
/-- The trace-zero direction is the second middle coordinate. -/
theorem rep_epsilon (m : ℕ) (d : Fˣ) : (rep m d (epsilon m d)).val = epsilonMatrix m := by
  ext x y
  obtain ⟨i, rfl⟩ := (coordEquiv m).surjective x
  obtain ⟨j, rfl⟩ := (coordEquiv m).surjective y
  rw [coordEquiv_apply, coordEquiv_apply, rep_apply, EvenOrthogonal.matrix,
    LinearMap.toMatrix'_apply, epsilonMatrix, Matrix.diagonal_apply, ← coord_inr_none]
  simp only [(coord_injective m).eq_iff]
  change EvenOrthogonal.reflect m F (Pi.single j 1) i = _
  by_cases hij : i = j <;> simp [EvenOrthogonal.reflect, hij]

private theorem map_special (e : full m d ≃* fullPoints m d) (he : ∀ g, (e g).val = rep m d g) :
    (EvenOrthogonal.special m d).map e.toMonoidHom = special m d := by
  ext x
  obtain ⟨g, rfl⟩ := e.surjective x
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  change g ∈ EvenOrthogonal.special m d ↔ (e g).val ∈ points m d
  rw [he]
  refine ⟨fun h => rep_mem_points ⟨g, h⟩, fun h => ?_⟩
  obtain ⟨g', hg'⟩ := exists_rep_eq h
  exact rep_injective hg' ▸ g'.property

end Coordinates

variable [CharZero F]

/-- In a paired basis, an isometry stabilizing the left flag with a wing has
inverse-transpose diagonal blocks. -/
private theorem special_of_wing_upper (c : Cuts m) (r : {r : F // r ^ 2 = d.val}) (g : full m d)
    (h : EvenOrthogonal.Wing.Upper c r g Sum.inl) : g ∈ EvenOrthogonal.special m d := by
  let R := EvenOrthogonal.Wing.rep c r
  have hzero : (R g).toBlocks₂₁ = 0 := by
    ext i j
    change R g (.inr i) (.inl j) = 0
    by_contra hn
    obtain ⟨_, _, he⟩ := h _ _ hn
    cases he
  have hdual : (R g).toBlocks₂₂ = (R g⁻¹).toBlocks₁₁ᵀ := by
    ext i j
    exact EvenOrthogonal.Wing.rep_dual c r g (.inr i) (.inr j)
  have hprod : (R g⁻¹).toBlocks₁₁ * (R g).toBlocks₁₁ = 1 := by
    have hmul : R g⁻¹ * R g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rw [← (R g⁻¹).fromBlocks_toBlocks, ← (R g).fromBlocks_toBlocks, hzero,
      Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one] at hmul
    simpa using (Matrix.fromBlocks_inj.mp hmul).1
  rw [EvenOrthogonal.mem_special_iff, EvenOrthogonal.matrix_det]
  change (LinearEquiv.det g.val).val = 1
  rw [LinearEquiv.coe_det, ← LinearMap.det_toMatrix (EvenOrthogonal.Wing.basis c r)]
  change (R g).det = 1
  rw [← (R g).fromBlocks_toBlocks, hzero, Matrix.det_fromBlocks_zero₂₁,
    hdual, Matrix.det_transpose, mul_comm, ← Matrix.det_mul, hprod, Matrix.det_one]

/-- Both a block upper triangular matrix and its inverse preserve the initial
coordinate spaces. Transport them back to the rational flag. -/
private theorem preserves_spaces (s : StandardFlag m d) (g : full m d)
    (hg : rep m d g ∈ Aubert.General.conjugateSubgroup (basis s)
      ((shape (SplitBC.cutLabel .sp (cells s))).parabolic F)) :
    ∀ V ∈ s.spaces, V.map g.val.toLinearMap = V := by
  rw [spaces_iff]
  rw [Aubert.General.mem_conjugateSubgroup] at hg
  change inBasis s (rep m d g) ∈ _ at hg
  have hi := Subgroup.inv_mem _ hg
  rw [mem_parabolic_iff F (SplitBC.cutLabel_monotone _)] at hg hi
  intro k hk
  rw [map_eq_iff, SplitBC.LeviBlocks.flag_map_le_iff, SplitBC.LeviBlocks.flag_map_le_iff]
  exact ⟨fun i j hi' hj => hg i j (SplitBC.LeviBlocks.cutLabel_lt_of_end _ hk hi' hj),
    fun i j hi' hj => hi i j (SplitBC.LeviBlocks.cutLabel_lt_of_end _ hk hi' hj)⟩

private theorem fullM_le_fullP_aux (s : StandardFlag m d) : fullM s ≤ fullP s := by
  unfold fullM fullP Aubert.General.conjugateSubgroup
  exact Subgroup.comap_mono (Subgroup.comap_mono
    ((shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).leviSubgroup_le_parabolic F))

variable (e : full m d ≃* fullPoints m d) (he : ∀ g, (e g).val = rep m d g)

include he in
private theorem special_of_unstable (s : StandardFlag m d) (hs : ¬s.Stable)
    (g : full m d) (hg : e g ∈ fullP s) : g ∈ EvenOrthogonal.special m d := by
  have h := mt (EvenOrthogonal.parabolicComponentStatement F m d s).2.1.mpr hs
  have hflag : stableFlag s = s := ite_eq_right (fun hl => h (.inr hl))
  change (e g).val ∈ Aubert.General.conjugateSubgroup (basis (stableFlag s))
    ((shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).parabolic F) at hg
  rw [he, hflag] at hg
  have hp := preserves_spaces s g hg
  rcases s with ⟨c, _ | r⟩
  · exact (h (.inl rfl)).elim
  · apply special_of_wing_upper c r g
    rw [EvenOrthogonal.Wing.upper_iff]
    intro b
    apply hp
    rw [(EvenOrthogonal.Wing.spaces c r).1]
    exact Set.mem_range_self b

include he in
private theorem epsilon_mem_of_stable (s : StandardFlag m d) (hs : s.Stable) :
    e (epsilon m d) ∈ fullM s := by
  have hw : (stableFlag s).wing = none := by
    rw [stableFlag]
    split
    · rfl
    · exact ((EvenOrthogonal.parabolicComponentStatement F m d s).2.1.mp hs).resolve_right
        (by assumption)
  have hb : basis (stableFlag s) = 1 := by rw [basis, hw]
  change (e (epsilon m d)).val ∈ Aubert.General.conjugateSubgroup (basis (stableFlag s))
    ((shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).leviSubgroup F)
  rw [he, Aubert.General.mem_conjugateSubgroup, hb, inv_one, one_mul, mul_one,
    mem_leviSubgroup_iff F (SplitBC.cutLabel_monotone _)]
  intro i j hij
  rw [rep_epsilon, epsilonMatrix, Matrix.diagonal_apply_ne _ (fun h => hij (congrArg _ h))]

/-- Compare on the special group, then either cancel the common reflection
or use that both subgroups lie in the special group. -/
private theorem map_of_components {H H₀ : Subgroup (full m d)} {K : Subgroup (fullPoints m d)}
    (h₀ : H₀ ≤ EvenOrthogonal.special m d)
    (hcomp : ∀ g : EvenOrthogonal.special m d, e g.val ∈ K ↔ g.val ∈ H₀)
    (hc : (EvenOrthogonal.TwoComponents H H₀ ∧ e (epsilon m d) ∈ K) ∨
      (H = H₀ ∧ ∀ g, e g ∈ K → g ∈ EvenOrthogonal.special m d)) :
    H.map e.toMonoidHom = K := by
  ext x
  obtain ⟨g, rfl⟩ := e.surjective x
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]
  rcases hc with ⟨hH, hK⟩ | ⟨rfl, hK⟩
  · have h (z : EvenOrthogonal.special m d) : z.val ∈ H ↔ e z.val ∈ K := by
      rw [hcomp z, ← hH.1, Subgroup.mem_inf, and_iff_left z.property]
    by_cases hg : g ∈ EvenOrthogonal.special m d
    · exact h ⟨g, hg⟩
    obtain ⟨z, rfl⟩ := (EvenOrthogonal.det_neg_one_iff g).mp
      ((EvenOrthogonal.notMem_special_iff g).mp hg)
    rw [map_mul, H.mul_mem_cancel_right hH.2.1, K.mul_mem_cancel_right hK]
    exact h z
  · exact ⟨fun hg => (hcomp ⟨g, h₀ hg⟩).mpr hg, fun hg => (hcomp ⟨g, hK g hg⟩).mp hg⟩

include he in
private theorem map_flag_subgroups (s : StandardFlag m d) :
    s.parabolic.map e.toMonoidHom = fullP s ∧ s.levi.map e.toMonoidHom = fullM s := by
  have herase : s.connectedP = (stableFlag s).connectedP ∧
      s.connectedM = (stableFlag s).connectedM := by
    unfold stableFlag
    split
    · exact (EvenOrthogonal.standardFlagStatement F m d s).2.2.2.2.2.2.2 (by assumption)
    · exact ⟨rfl, rfl⟩
  have hp (g : EvenOrthogonal.special m d) : e g.val ∈ fullP s ↔ g.val ∈ s.connectedP := by
    change (e g.val).val ∈ Aubert.General.conjugateSubgroup (basis (stableFlag s))
      ((shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).parabolic F) ↔ _
    rw [he, herase.1]
    exact rep_mem_parabolic_iff (stableFlag s) g
  have hm (g : EvenOrthogonal.special m d) : e g.val ∈ fullM s ↔ g.val ∈ s.connectedM := by
    change (e g.val).val ∈ Aubert.General.conjugateSubgroup (basis (stableFlag s))
      ((shape (SplitBC.cutLabel .sp (cells (stableFlag s)))).leviSubgroup F) ↔ _
    rw [he, herase.2]
    exact rep_mem_levi_iff (stableFlag s) g
  have hP : s.connectedP ≤ EvenOrthogonal.special m d := inf_le_left
  have hM : s.connectedM ≤ s.connectedP := inf_le_left
  obtain ⟨_, _, _, hstable, hunstable⟩ := EvenOrthogonal.parabolicComponentStatement F m d s
  by_cases hs : s.Stable
  · obtain ⟨_, cp, cm, _⟩ := hstable hs
    have hε := epsilon_mem_of_stable e he s hs
    exact ⟨map_of_components e hP hp (.inl ⟨cp, fullM_le_fullP_aux s hε⟩),
      map_of_components e (hM.trans hP) hm (.inl ⟨cm, hε⟩)⟩
  · obtain ⟨cp, cm, _⟩ := hunstable hs
    have h := special_of_unstable e he s hs
    exact ⟨map_of_components e hP hp (.inr ⟨cp, h⟩),
      map_of_components e (hM.trans hP) hm (.inr ⟨cm, fun g hg => h g (fullM_le_fullP_aux s hg)⟩)⟩

/-- The rational and matrix models agree on the full group, the determinant-one
subgroup, the reflection and both subgroups attached to every standard flag. -/
theorem fullComparison : FullComparisonStatement.{u} := by
  intro p _ F m d
  have : CharZero F.Carrier :=
    charZero_of_injective_algebraMap (algebraMap (Padic p) F.Carrier).injective
  obtain ⟨e, he⟩ := exists_fullEquiv m d
  refine ⟨e, fun g i j => ?_, map_special e he, ?_, map_flag_subgroups e he⟩
  · rw [he, rep_apply]
  · rw [he, rep_epsilon]

end Langlands.Endoscopy.ClassicalTits.Even
