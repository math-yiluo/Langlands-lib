import Langlands.Global.LeftCosetSpace
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Open-subgroup orbits on left homogeneous quotients -/

noncomputable section

open Set Topology

set_option autoImplicit false

namespace Langlands.Global.LeftCosetSpace

variable {G : Type*} [Group G] [TopologicalSpace G]
  (Γ : Subgroup G) (U : OpenSubgroup G) (x : G)

/-- The stabilizer in the open subgroup of the point represented by `x`. -/
def openSubgroupStabilizer : Subgroup U :=
  (Γ.comap (MulAut.conj x).toMonoidHom).comap U.toSubgroup.subtype

local notation "Δ" => openSubgroupStabilizer Γ U x

private theorem mk_mul_eq_mk_mul_iff (u v : U) :
    mk Γ (x * (u : G)) = mk Γ (x * (v : G)) ↔ mk Δ u = mk Δ v := by
  rw [mk_eq_mk_iff, mk_eq_mk_iff]
  have h : (x * (v : G)) * (x * (u : G))⁻¹ =
      x * (((v * u⁻¹ : U) : G)) * x⁻¹ := by
    change (x * (v : G)) * (x * (u : G))⁻¹ = x * ((v : G) * (u : G)⁻¹) * x⁻¹
    simp only [mul_inv_rev, mul_assoc]
  rw [h]
  rfl

/-- The quotient of `U` by its stabilizer maps to the right orbit of `Γ x`. -/
def openSubgroupOrbitMap : LeftCosetSpace Δ → LeftCosetSpace Γ :=
  Quotient.lift (fun u : U => mk Γ (x * (u : G))) fun u v huv =>
    (mk_mul_eq_mk_mul_iff Γ U x u v).mpr (Quotient.sound huv)

@[simp]
theorem openSubgroupOrbitMap_mk (u : U) :
    openSubgroupOrbitMap Γ U x (mk Δ u) = mk Γ (x * (u : G)) :=
  rfl

theorem openSubgroupOrbitMap_injective : Function.Injective (openSubgroupOrbitMap Γ U x) := by
  intro q q'
  induction q using Quotient.inductionOn with
  | h u =>
    induction q' using Quotient.inductionOn with
    | h v =>
      exact (mk_mul_eq_mk_mul_iff Γ U x u v).mp

variable [IsTopologicalGroup G]

theorem isOpenEmbedding_openSubgroupOrbitMap :
    IsOpenEmbedding (openSubgroupOrbitMap Γ U x) := by
  let : IsTopologicalGroup U := inferInstanceAs (IsTopologicalGroup U.toSubgroup)
  apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  have hcont : Continuous (fun u : U => mk Γ (x * (u : G))) :=
    (continuous_mk Γ).comp (continuous_const.mul continuous_subtype_val)
  refine ⟨(isOpenQuotientMap_mk Δ).continuous_comp_iff.mp hcont,
    openSubgroupOrbitMap_injective Γ U x, ?_⟩
  intro s hs
  have huv : IsOpen ((mk Δ) ⁻¹' s) := hs.preimage (continuous_mk Δ)
  have himage : (openSubgroupOrbitMap Γ U x) '' s =
      (fun u : U => mk Γ (x * (u : G))) '' ((mk Δ) ⁻¹' s) := by
    ext q
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨u, rfl⟩ := mk_surjective Δ y
      exact ⟨u, hy, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨mk Δ u, hu, rfl⟩
  rw [himage]
  exact ((isOpenQuotientMap_mk Γ).isOpenMap.comp
    ((isOpenMap_mul_left x).comp U.isOpen.isOpenMap_subtype_val)) _ huv

omit [IsTopologicalGroup G] in
/-- The open-subgroup orbit map intertwines right translation by that subgroup. -/
theorem openSubgroupOrbitMap_rightTranslate (u : U) (q : LeftCosetSpace Δ) :
    openSubgroupOrbitMap Γ U x (rightTranslate Δ u q) =
      rightTranslate Γ (u : G) (openSubgroupOrbitMap Γ U x q) := by
  induction q using Quotient.inductionOn with
  | h v =>
    change mk Γ (x * ((v : G) * (u : G))) = mk Γ (x * (v : G) * (u : G))
    rw [mul_assoc]

/-- The open orbits are also closed because they partition the quotient. -/
theorem isClosed_range_openSubgroupOrbitMap :
    IsClosed (range (openSubgroupOrbitMap Γ U x)) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨y, rfl⟩ := mk_surjective Γ q
  have hy : mk Γ y ∈ range (openSubgroupOrbitMap Γ U y) := by
    refine ⟨mk (openSubgroupStabilizer Γ U y) 1, ?_⟩
    rw [openSubgroupOrbitMap_mk, Subgroup.coe_one, mul_one]
  refine Filter.mem_of_superset
    ((isOpenEmbedding_openSubgroupOrbitMap Γ U y).isOpen_range.mem_nhds hy) ?_
  rintro p ⟨qv, rfl⟩ ⟨qu, he⟩
  obtain ⟨v, rfl⟩ := mk_surjective (openSubgroupStabilizer Γ U y) qv
  obtain ⟨u, rfl⟩ := mk_surjective Δ qu
  have h : mk Γ (x * (u : G)) = mk Γ (y * (v : G)) := he
  have h' := congrArg (rightTranslate Γ ((v : G)⁻¹)) h
  rw [rightTranslate_mk, rightTranslate_mk, mul_inv_cancel_right] at h'
  apply hq
  refine ⟨mk Δ (u * v⁻¹), ?_⟩
  change mk Γ (x * ((u : G) * (v : G)⁻¹)) = mk Γ y
  rwa [← mul_assoc]

theorem compactSpace_openSubgroupOrbit [CompactSpace (LeftCosetSpace Γ)] :
    CompactSpace (LeftCosetSpace Δ) := by
  apply isCompact_univ_iff.mp
  apply (isOpenEmbedding_openSubgroupOrbitMap Γ U x).isEmbedding.isCompact_iff.mpr
  rw [image_univ]
  exact (isClosed_range_openSubgroupOrbitMap Γ U x).isCompact

/-- A discrete subgroup has discrete stabilizers on the open-subgroup orbits. -/
theorem discreteTopology_openSubgroupStabilizer [DiscreteTopology Γ] :
    DiscreteTopology Δ := by
  let e : Δ → Γ := fun u => ⟨x * ((u.val : U) : G) * x⁻¹, u.property⟩
  refine DiscreteTopology.of_continuous_injective (f := e) ?_ ?_
  · show Continuous e
    exact ((continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val)).mul
      continuous_const).subtype_mk _
  · intro u v huv
    have he : x * ((u.val : U) : G) * x⁻¹ = x * ((v.val : U) : G) * x⁻¹ :=
      congrArg Subtype.val huv
    exact Subtype.ext (Subtype.ext (mul_left_cancel (mul_right_cancel he)))

end Langlands.Global.LeftCosetSpace
