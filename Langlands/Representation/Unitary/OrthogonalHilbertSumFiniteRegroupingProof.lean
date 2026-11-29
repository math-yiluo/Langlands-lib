import Langlands.Representation.Unitary.OrthogonalHilbertSumFiniteRegroupingStatement

/-! # Regrouping a Hilbert sum along finite fibres -/

noncomputable section

set_option autoImplicit false

universe uK uH uI uB

namespace Langlands.Analysis

/-- A finite fibre sum is the fixed space of the sum of its original projections. -/
theorem orthogonalHilbertSumFiniteRegrouping :
    OrthogonalHilbertSumFiniteRegroupingStatement.{uK,uH,uI,uB} := by
  classical
  intro 𝕜 _ H _ _ _ I B P _ label _ hSum Q
  let fibreProjection (b : B) : H →L[𝕜] H :=
    ∑ i : {i : I // label i = b}, (P i.val).starProjection
  have hFibre (b : B) : OrthogonalFamily 𝕜 (fun i : {i : I // label i = b} => ↥(P i.val))
      (fun i => (P i.val).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    exact hSum.OrthogonalFamily.isOrtho (fun h => hij (Subtype.ext h))
  have hRange (b : B) (x : H) : fibreProjection b x ∈ Q b := by
    change (∑ i : {i : I // label i = b}, (P i.val).starProjection) x ∈ Q b
    rw [sum_apply]
    exact Submodule.sum_mem _ fun i _ =>
      le_iSup (fun i : {i : I // label i = b} => P i.val) i
        ((P i.val).starProjection_apply_mem x)
  have hClosed (b : B) : IsClosed (Q b : Set H) := by
    have hFix : (Q b : Set H) = {x | fibreProjection b x = x} := by
      ext x
      change x ∈ Q b ↔ fibreProjection b x = x
      exact ⟨fun hx => by
        simpa only [fibreProjection, sum_apply] using
          (hFibre b).sum_projection_of_mem_iSup x hx,
        fun hx => hx ▸ hRange b x⟩
    rw [hFix]
    exact isClosed_eq (fibreProjection b).continuous continuous_id
  let (b : B) : CompleteSpace (Q b) := (hClosed b).completeSpace_coe
  refine ⟨?_, ?_, hClosed, ?_⟩
  · apply IsHilbertSum.mkInternal
    · apply OrthogonalFamily.of_pairwise
      intro b c hbc
      apply Submodule.isOrtho_iSup_left.mpr
      intro i
      apply Submodule.isOrtho_iSup_right.mpr
      intro j
      apply hSum.OrthogonalFamily.isOrtho
      intro hij
      exact hbc (i.property.symm.trans ((congrArg label hij).trans j.property))
    · have hOriginal : (⨆ i, P i).topologicalClosure = ⊤ := by
        simpa only [Submodule.subtypeₗᵢ_toLinearMap, Submodule.range_subtype] using
          hSum.OrthogonalFamily.range_linearIsometry.symm.trans
            (LinearMap.range_eq_top.mpr hSum.surjective_isometry)
      have hLe : (⨆ i, P i) ≤ ⨆ b, Q b := iSup_le fun i =>
        (le_iSup (fun j : {j : I // label j = label i} => P j.val) ⟨i, rfl⟩).trans
          (le_iSup Q (label i))
      rw [← hOriginal]
      exact Submodule.topologicalClosure_mono hLe
  · intro T hT b x hx
    have hLe : Q b ≤ (Q b).comap T := iSup_le fun i y hy =>
      le_iSup (fun j : {j : I // label j = b} => P j.val) i (hT i.val y hy)
    exact hLe hx
  · intro b x
    let : CompleteSpace (Q b) := (hClosed b).completeSpace_coe
    change (Q b).starProjection x = _
    calc
      (Q b).starProjection x =
          ∑ i : {i : I // label i = b}, (P i.val).starProjection ((Q b).starProjection x) :=
        ((hFibre b).sum_projection_of_mem_iSup _ ((Q b).starProjection_apply_mem x)).symm
      _ = ∑ i : {i : I // label i = b}, (P i.val).starProjection x := by
        apply Finset.sum_congr rfl
        intro i _
        exact congrArg (fun f : H →L[𝕜] H => f x)
          (Submodule.starProjection_comp_starProjection_of_le
            (le_iSup (fun j : {j : I // label j = b} => P j.val) i))

end Langlands.Analysis
