import Langlands.Endoscopy.Weighted.IntegralChamberHeights
import Langlands.Endoscopy.Weighted.IntegralDualLattice
import Langlands.Endoscopy.Weighted.DiagonalFixedLattice

/-! # The cocharacter lattice in a relative fixed space -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule Module InvariantFrame
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}
  {M N : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace InvariantFrame

theorem span_vector (e : V ≃ₗ[ℝ] RealCocharacters D) : span ℝ (Set.range (vector e)) = ⊤ := by
  have h : span ℚ (Set.range (ratMap D.Y)) = ⊤ := by
    have h' := baseChange_top (R := ℤ) (M := D.Y) ℚ
    rw [baseChange_eq_span, Submodule.map_top] at h'
    exact h'
  have hs := congrArg (fun L : Submodule ℚ D.YQ =>
    (L.baseChange ℝ).map (cocharacterEquiv e).toLinearMap) h
  rw [baseChange_span, map_span, ← Set.range_comp, ← Set.range_comp, baseChange_top,
    Submodule.map_top, LinearEquiv.range] at hs
  exact hs

/-- Integral test vectors suffice to check vanishing of a character on the
fixed centre. The image of evaluation at each real point is free over ℤ. -/
theorem eval_zero_fixed {x : D.X}
    (h : ∀ y, vector e y ∈ fixedFlat e σ N → D.datum.toLinearMap x y = 0)
    {v : V} (hv : v ∈ fixedFlat e σ N) : e v (ratMap D.X x) = 0 := by
  let a : D.X →ₗ[ℤ] ℝ := ((e v).restrictScalars ℤ).comp (ratMap D.X)
  let : IsTorsionFree ℤ ℝ := IsTorsionFree.trans ℝ
  suffices hz : a.rangeRestrict x = 0 from congrArg Subtype.val hz
  apply (Module.forall_dual_apply_eq_zero_iff ℤ _).mp
  intro z
  obtain ⟨y, hy⟩ := D.datum.flip.toPerfPair.surjective (z.comp a.rangeRestrict)
  have hm : vector e y ∈ fixedFlat e σ N := by
    rw [← mem_integralFixedFlat_iff, hy]
    constructor
    · intro i hi
      have hi' : a.rangeRestrict (D.datum.root i) = 0 :=
        Subtype.ext (hv.1 _ ⟨i, hi, rfl⟩)
      rw [LinearMap.comp_apply, hi', map_zero]
    · intro g χ
      exact congrArg z (show a.rangeRestrict ((σ g).weightEquiv χ) = a.rangeRestrict χ from
        Subtype.ext (hv.2 g (ratMap D.X χ)))
  exact (DFunLike.congr_fun hy x).symm.trans (h y hm)

variable [FiniteDimensional ℝ V]

theorem eval_zero_orthogonal (he : InvariantFrame σ e) {x : D.X}
    (h : ∀ y, vector e y ∈ (fixedFlat e σ M)ᗮ → D.datum.toLinearMap x y = 0)
    {v : V} (hv : v ∈ (fixedFlat e σ M)ᗮ) : e v (ratMap D.X x) = 0 := by
  have hs := he.relation_space M
  rw [baseChange_span, map_span, Set.image_image, Set.image_image] at hs
  change span ℝ (vector e '' (centerRelations D σ M : Set D.Y)) = _ at hs
  rw [← hs] at hv
  induction hv using span_induction with
  | mem v hv =>
    obtain ⟨y, hy, rfl⟩ := hv
    rw [eval_vector, Int.cast_eq_zero]
    exact h y (hs ▸ subset_span ⟨y, hy, rfl⟩)
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul _ _ _ ha => simp [ha]

end InvariantFrame

variable [FiniteDimensional ℝ V]

private def projectFace (A L : Submodule ℝ V) : V →ₗ[ℝ] ↥(A ⊓ Lᗮ) :=
  (A ⊓ Lᗮ).orthogonalProjectionOnto.toLinearMap

private theorem projectFace_self {A L : Submodule ℝ V} (v : ↥(A ⊓ Lᗮ)) :
    projectFace A L v.val = v := orthogonalProjectionOnto_mem_subspace_eq_self v

private theorem projectFace_zero {A L : Submodule ℝ V} {v : V} (hv : v ∈ L) :
    projectFace A L v = 0 :=
  orthogonalProjectionOnto_eq_zero_iff.mpr (orthogonal_le inf_le_right
    (L.le_orthogonal_orthogonal hv))

private theorem residual_mem {A L : Submodule ℝ V} (hle : L ≤ A) {v : V} (hv : v ∈ A) :
    v - (projectFace A L v).val ∈ L := by
  change v - (A ⊓ Lᗮ).starProjection v ∈ L
  have hl := L.starProjection_apply_mem v
  have h : (A ⊓ Lᗮ).starProjection v = v - L.starProjection v := by
    apply eq_starProjection_of_mem_orthogonal
    · exact ⟨A.sub_mem hv (hle hl), L.sub_starProjection_mem_orthogonal v⟩
    rw [sub_sub_cancel]
    exact orthogonal_le inf_le_right (L.le_orthogonal_orthogonal hl)
  rwa [h, sub_sub_cancel]

namespace InvariantCut

/-- The real linear map underlying the cocharacter coordinates in a face. -/
def truncationProjection (e : V ≃ₗ[ℝ] RealCocharacters D) (σ : Γ →* D.datum.Aut)
    (M N : Set D.I) : V →ₗ[ℝ] ↥(inside e σ M ⊓ (inside e σ N)ᗮ) where
  toFun v := projectFace (inside e σ M) (inside e σ N)
    (insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto v)).val
  map_add' v w := by
    rw [map_add]
    exact map_add (projectFace (inside e σ M) (inside e σ N))
      (insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto v)).val
      (insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto w)).val
  map_smul' r v := by
    rw [map_smul]
    exact map_smul (projectFace (inside e σ M) (inside e σ N)) r
      (insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto v)).val

theorem truncationProjection_surjective :
    Function.Surjective (truncationProjection e σ M N) := by
  intro v
  refine ⟨v.val.val, ?_⟩
  have hv : (insidePoint e σ M
      ((fixedFlat e σ M).orthogonalProjectionOnto v.val.val)).val = v.val :=
    Subtype.ext (starProjection_eq_self_iff.mpr v.property.1)
  rw [truncationProjection, LinearMap.coe_mk, AddHom.coe_mk, hv, projectFace_self]

theorem truncationProjection_orthogonal {v : V} (hv : v ∈ (fixedFlat e σ M)ᗮ) :
    truncationProjection e σ M N v = 0 := by
  have hz : (insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto v)).val = 0 :=
    Subtype.ext ((starProjection_apply_eq_zero_iff _).mpr hv)
  rw [truncationProjection, LinearMap.coe_mk, AddHom.coe_mk, hz, map_zero]

omit [FiniteDimensional ℝ V] in
private theorem flat_inclusion (h : M ⊆ N) : fixedFlat e σ N ≤ fixedFlat e σ M := by
  intro v hv
  refine ⟨?_, hv.2⟩
  rintro _ ⟨i, hi, rfl⟩
  exact hv.1 _ ⟨i, h hi, rfl⟩

theorem truncationProjection_centre (h : M ⊆ N) {v : V} (hv : v ∈ fixedFlat e σ N) :
    truncationProjection e σ M N v = 0 := by
  rw [truncationProjection, LinearMap.coe_mk, AddHom.coe_mk]
  apply projectFace_zero
  change (fixedFlat e σ M).starProjection v ∈ fixedFlat e σ N
  rwa [starProjection_eq_self_iff.mpr (flat_inclusion h hv)]

theorem projection_eval (he : InvariantFrame σ e) (h : M ⊆ N) {x : D.X}
    (hx : ∀ y, truncationProjection e σ M N (vector e y) = 0 → D.datum.toLinearMap x y = 0)
    (v : V) : e (truncationProjection e σ M N v).val.val (ratMap D.X x) =
      e v (ratMap D.X x) := by
  let a := insidePoint e σ M ((fixedFlat e σ M).orthogonalProjectionOnto v)
  have ha : e (v - a.val.val) (ratMap D.X x) = 0 :=
    eval_zero_orthogonal he (fun y hy => hx y (truncationProjection_orthogonal hy))
      ((fixedFlat e σ M).sub_starProjection_mem_orthogonal v)
  have hle : inside e σ N ≤ inside e σ M := fun _ hv => flat_inclusion h hv
  have hb : e (a.val.val - (truncationProjection e σ M N v).val.val) (ratMap D.X x) = 0 :=
    eval_zero_fixed (fun y hy => hx y (truncationProjection_centre h hy))
      (show a.val.val - (truncationProjection e σ M N v).val.val ∈ fixedFlat e σ N from
        residual_mem hle a.property)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at ha hb
  exact (ha.trans hb).symm

/-- The face coordinates used for the chamber heights span a full lattice
in the relative fixed space. -/
theorem faceVector_hasLatticeBasis (he : InvariantFrame σ e) (h : M ⊆ N) :
    HasLatticeBasis (HeightBlock.faceVector (heightVector e σ M) (inside e σ N)).range := by
  let p := truncationProjection e σ M N
  apply HasLatticeBasis.of_range
  · have hs := congrArg (Submodule.map p) (span_vector e)
    rw [map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.mpr (show Function.Surjective p from truncationProjection_surjective)]
      at hs
    exact hs
  intro z hz
  obtain ⟨x, rfl⟩ := D.datum.toPerfPair.surjective z
  let f : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => e v (ratMap D.X x)
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  refine ⟨(f.comp (ambient e σ).subtype).comp (inside e σ M ⊓ (inside e σ N)ᗮ).subtype,
    fun y => ?_⟩
  exact (projection_eval he h (x := x) hz (vector e y)).trans (eval_vector e y x)

end InvariantCut
end Langlands.Endoscopy.Weighted
