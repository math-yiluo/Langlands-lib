import Langlands.Endoscopy.Weighted.InducedAuxiliaryHeights
import Langlands.Endoscopy.Weighted.PairedInvariantFrameProof

/-! # Projected coroots in the fixed space and induced coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection RootInduction Submodule GMFamily InvariantFrame
open scoped TensorProduct
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}

namespace InvariantCut
variable (h : InvariantCut σ M)

include h in
/-- The unprojected coroot detects whether a cut retains its root. -/
theorem root_of_coroot_mem (he : InvariantFrame σ e) {i : D.I}
    (hv : vector e (D.datum.coroot i) ∈ (fixedFlat e σ M)ᗮ) : i ∈ M := by
  have hs (U : Set D.I) : span ℝ (vector e '' (centerRelations D σ U : Set D.Y)) =
      (fixedFlat e σ U)ᗮ := by
    have hh := he.relation_space U
    rw [baseChange_span, map_span, Set.image_image, Set.image_image] at hh
    exact hh
  have hl : (fixedFlat e σ {i})ᗮ ≤ (fixedFlat e σ M)ᗮ := by
    rw [← hs]
    apply span_le.mpr
    let K := ((fixedFlat e σ M)ᗮ.restrictScalars ℤ).comap (vector e)
    have hh : centerRelations D σ {i} ≤ K.toAddSubgroup := by
      apply show _ ≤ K from sup_le (span_le.mpr ?_) (span_le.mpr ?_)
      · intro y hy
        change vector e y ∈ (fixedFlat e σ M)ᗮ
        rw [← hs]
        exact subset_span ⟨_, mem_sup_left (subset_span hy), rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        rw [Set.mem_singleton_iff] at hj
        subst j
        exact hv
    rintro _ ⟨y, hy, rfl⟩
    exact hh hy
  have hp := orthogonal_le hl
  rw [orthogonal_orthogonal, orthogonal_orthogonal] at hp
  exact (h.flat_le_iff e).mp hp (Set.mem_singleton i)

/-- The projected vector as a point of the real fixed space. -/
def corootPoint (e : V ≃ₗ[ℝ] RealCocharacters D) (i : D.I) : ambient e σ :=
  ⟨PairedInterval.projectedCoroot (h.spaces e) e i,
    ⟨by simp [geometricFlat, BasedDatum.roots],
      (show PairedInterval.projectedCoroot (h.spaces e) e i ∈ fixedFlat e σ M from
        starProjection_apply_mem ((h.spaces e).flat ⊥) _).2⟩⟩

theorem corootPoint_mem_iff (he : InvariantFrame σ e) (i : D.I) (N : h.Interval) :
    h.corootPoint e i ∈ (h.fixedSpaces e).relative N ↔ i ∈ N.roots := by
  have ht (v : ambient e σ) : v ∈ (h.fixedSpaces e).relative N ↔
      v.val ∈ (h.spaces e).relative N := by
    have hm := relativeFlat_eq_map e σ M N.roots
    rw [relativeSpace, centralSpace_relativeRoots] at hm
    change v ∈ inside e σ M ⊓ (inside e σ N.roots)ᗮ ↔ v.val ∈ relativeFlat e σ M N.roots
    rw [hm]
    exact ⟨fun hv => ⟨_, hv, rfl⟩, fun ⟨_, hv, hh⟩ => (Subtype.ext hh) ▸ hv⟩
  rw [ht]
  refine ⟨fun hp => N.cut.root_of_coroot_mem he ?_, PairedInterval.projectedCoroot_mem he rfl⟩
  let x := vector e (D.datum.coroot i)
  have hz := orthogonal_le ((h.spaces e).antitone (show ⊥ ≤ N from bot_le))
    (((h.spaces e).flat ⊥).sub_starProjection_mem_orthogonal x)
  have hy := ((h.spaces e).flat N)ᗮ.add_mem hz hp.2
  change x - ((h.spaces e).flat ⊥).starProjection x + ((h.spaces e).flat ⊥).starProjection x ∈ _ at hy
  rwa [sub_add_cancel] at hy

end InvariantCut

namespace InducedDatum
variable {R : Node S} (F : InducedDatum ρ R)

omit [FiniteDimensional ℝ V] in
theorem vector_coroot (e : V ≃ₗ[ℝ] RealCocharacters D) (j : F.H.I) :
    vector (F.frame e) (F.H.datum.coroot j) = vector e (D.datum.coroot (F.index j)) := by
  apply (F.frame e).injective
  have ht (x : F.H.X) :
      F.frame e (vector (F.frame e) (F.H.datum.coroot j)) (ratMap F.H.X x) =
        F.frame e (vector e (D.datum.coroot (F.index j))) (ratMap F.H.X x) := by
    rw [eval_vector, F.pairing]
    exact (eval_vector e _ (F.restrict.e x)).symm
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    rw [← mul_one a, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    exact congrArg (a • ·) (ht x)
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]

/-- Ellipticity identifies the base flats, so the two projected vectors
agree in the same Euclidean coordinates. -/
theorem corootPoint_val (h : InvariantCut σ M) (k : InvariantCut F.η F.T)
    (he : InvariantFrame σ e) (E : RootInduction ρ σ S M) (j : F.H.I) :
    (k.corootPoint (F.frame e) j).val = (h.corootPoint e (F.index j)).val := by
  have hM := (he.center_index_iff (he.twist E) E.center_le).mp E.elliptic
  simp only [InvariantCut.corootPoint, PairedInterval.projectedCoroot,
    InvariantCut.flat, InvariantCut.Interval.roots_bot, F.flat_push, F.push_base, hM,
    F.vector_coroot]

end InducedDatum
end Langlands.Endoscopy.Weighted
