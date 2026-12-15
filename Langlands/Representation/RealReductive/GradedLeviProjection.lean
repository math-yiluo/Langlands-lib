import Langlands.Representation.RealReductive.GradedParabolicLie

/-! # The projection to degree zero of a graded parabolic -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealGrading

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] {M : Type*} [LieRing M] [LieAlgebra ℂ M]
  (T : L) (i : M →ₗ⁅ℂ⁆ L) (hi : Function.Injective i)
  (hr : LinearMap.range i.toLinearMap = LinearMap.ker (LieAlgebra.ad ℂ L T))

include hr in
theorem mem_nonnegativeLie_of_range (Y : M) : i Y ∈ nonnegativeLie T := by
  change i Y ∈ nonnegativePart _
  rw [nonnegativePart_eq, ← hr]
  exact Submodule.mem_sup_left ⟨Y, rfl⟩

include hi hr in
private theorem exists_projection (X : nonnegativeLie T) :
    ∃! Y : M, (X : L) - i Y ∈ positivePart T := by
  have hx : (X : L) ∈ nonnegativePart (LieAlgebra.ad ℂ L T) := X.property
  rw [nonnegativePart_eq, ← hr, Submodule.mem_sup] at hx
  obtain ⟨_, ⟨Y, rfl⟩, B, hB, he⟩ := hx
  change i Y + B = (X : L) at he
  have hy : (X : L) - i Y ∈ positivePart T := by rwa [← he, add_sub_cancel_left]
  refine ⟨Y, hy, fun Z hz => hi (sub_eq_zero.mp ?_)⟩
  apply Submodule.disjoint_def.mp (disjoint_ker_positivePart T)
  · rw [← hr, ← map_sub]
    exact ⟨_, rfl⟩
  · simpa only [sub_sub_sub_cancel_left] using (positivePart T).sub_mem hy hz

private def project (X : nonnegativeLie T) (hi : Function.Injective i)
    (hr : LinearMap.range i.toLinearMap = LinearMap.ker (LieAlgebra.ad ℂ L T)) : M :=
  (exists_projection T i hi hr X).choose

include hi hr in
private theorem project_spec (X : nonnegativeLie T) :
    (X : L) - i (project T i X hi hr) ∈ positivePart T :=
  (exists_projection T i hi hr X).choose_spec.1

include hi hr in
private theorem project_eq (X : nonnegativeLie T) (Y : M)
    (h : (X : L) - i Y ∈ positivePart T) : project T i X hi hr = Y :=
  ((exists_projection T i hi hr X).choose_spec.2 Y h).symm

/-- Projection along the positive ideal to an algebra embedded as degree zero. -/
def leviProjection (hi : Function.Injective i)
    (hr : LinearMap.range i.toLinearMap = LinearMap.ker (LieAlgebra.ad ℂ L T)) :
    nonnegativeLie T →ₗ⁅ℂ⁆ M where
  toFun X := project T i X hi hr
  map_add' X Y := by
    apply project_eq
    change (X : L) + (Y : L) - i _ ∈ positivePart T
    rw [map_add, add_sub_add_comm]
    exact (positivePart T).add_mem (project_spec T i hi hr X) (project_spec T i hi hr Y)
  map_smul' c X := by
    apply project_eq
    change c • (X : L) - i (c • _) ∈ positivePart T
    rw [map_smul, ← smul_sub]
    exact (positivePart T).smul_mem c (project_spec T i hi hr X)
  map_lie' {X Y} := by
    apply project_eq
    rw [LieSubalgebra.coe_bracket, LieHom.map_lie]
    let A := i (project T i X hi hr)
    let B := i (project T i Y hi hr)
    have hx : (X : L) - A ∈ positivePart T := project_spec T i hi hr X
    have hy : (Y : L) - B ∈ positivePart T := project_spec T i hi hr Y
    have hb : B ∈ nonnegativeLie T := mem_nonnegativeLie_of_range T i hr _
    have h := (positivePart T).sub_mem (lie_mem_positivePart X.property hy) (lie_mem_positivePart hb hx)
    rw [lie_sub, lie_sub, ← lie_skew B (X : L), ← lie_skew B A, neg_sub_neg, sub_sub_sub_cancel_right] at h
    exact h

theorem leviProjection_eq_iff (X : nonnegativeLie T) (Y : M) :
    leviProjection T i hi hr X = Y ↔ (X : L) - i Y ∈ positivePart T := by
  refine ⟨fun h => ?_, project_eq T i hi hr X Y⟩
  rw [← h]
  exact project_spec T i hi hr X

theorem leviProjection_inclusion (Y : M) :
    leviProjection T i hi hr ⟨i Y, mem_nonnegativeLie_of_range T i hr Y⟩ = Y := by
  rw [leviProjection_eq_iff]
  change i Y - i Y ∈ positivePart T
  rw [sub_self]; exact Submodule.zero_mem _

theorem leviProjection_ker :
    (LinearMap.ker (leviProjection T i hi hr).toLinearMap).map
      (nonnegativeLie T).toSubmodule.subtype = positivePart T := by
  ext X
  constructor
  · rintro ⟨Y, hy, rfl⟩
    have h := (leviProjection_eq_iff T i hi hr Y 0).mp hy
    rw [map_zero, sub_zero] at h
    exact h
  · intro hx
    let Y : nonnegativeLie T := ⟨X, positivePart_le T hx⟩
    refine ⟨Y, (leviProjection_eq_iff T i hi hr Y 0).mpr ?_, rfl⟩
    rw [map_zero, sub_zero]
    exact hx

theorem leviProjection_equivariant (e : L ≃ₗ⁅ℂ⁆ L) (he : e T = T) (f : M → M)
    (hf : ∀ Y, i (f Y) = e (i Y)) (X : nonnegativeLie T) :
    leviProjection T i hi hr ⟨e X, (map_mem_nonnegativeLie_iff T e he _).mpr X.property⟩ =
      f (leviProjection T i hi hr X) := by
  rw [leviProjection_eq_iff, hf]
  change e (X : L) - e _ ∈ positivePart T
  rw [← map_sub]
  exact map_part (0 < ·) T e he (project_spec T i hi hr X)

end Langlands.RealReductive.RealGrading
