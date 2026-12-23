import Langlands.Endoscopy.Weighted.TransverseCoset
import Langlands.Endoscopy.Weighted.NonstandardCentralizersProof

/-! # The transverse coset on a relative Levi line -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard CentralProjection Multiplicative Classical
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

private theorem annihilator_cyclic_sup {X : Type*} [AddCommGroup X]
    [Module.Finite ℤ X] [Module.Free ℤ X] (A : AddSubgroup X) (x : X)
    (hi : (latticeAnnihilator (A ⊔ AddSubgroup.zmultiples x)).relIndex
      (latticeAnnihilator A) = 0) :
    latticeAnnihilator A ⊔ latticeAnnihilator (AddSubgroup.zmultiples x) = ⊤ := by
  have hn : ratMap X x ∉ rationalRelations A := by
    intro hx
    refine (annihilator_relIndex_iff _ _).mpr ?_ hi
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.mp hy
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb
    rw [map_add, map_zsmul]
    exact (rationalRelations A).add_mem (Submodule.subset_span ⟨a, ha, rfl⟩)
      ((rationalRelations A).toAddSubgroup.zsmul_mem hx m)
  have hd : A ⊓ AddSubgroup.zmultiples x = ⊥ := by
    apply eq_bot_iff.mpr
    rintro y ⟨ha, hy⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    by_cases hm : m = 0
    · simp [hm]
    have ht : ratMap X (m • x) ∈ rationalRelations A := Submodule.subset_span ⟨_, ha, rfl⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ] at ht
    exact (hn ((Submodule.smul_mem_iff _ (Int.cast_ne_zero.mpr hm : (m : ℚ) ≠ 0)).mp ht)).elim
  rw [← latticeAnnihilator_inf, hd]
  refine top_unique fun χ _ y hy => ?_
  have he : y = 1 := congrArg ofAdd (show y.toAdd = 0 from hy)
  rw [he, map_one]

private theorem eq_of_intermediate_line {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A H B : Submodule ℝ V}
    (ha : A ≤ H) (hb : H < B) (hr : Module.finrank ℝ (B ⊓ Aᗮ : Submodule ℝ V) = 1) :
    A = H := by
  by_contra h
  have hn : H ⊓ Aᗮ ≠ ⊥ := by
    intro hz
    have he := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection ha
    rw [inf_comm, hz, sup_bot_eq] at he
    exact h he
  have : Nontrivial (H ⊓ Aᗮ : Submodule ℝ V) := Submodule.nontrivial_iff_ne_bot.mpr hn
  have heq := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right Aᗮ hb.le)
    (by rw [hr]; exact Module.finrank_pos)
  have he := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection (ha.trans hb.le)
  rw [inf_comm, ← heq] at he
  exact hb.not_ge (he.ge.trans (sup_le ha inf_le_left))

namespace InvariantCut
variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {e : V ≃ₗ[ℝ] RealCocharacters D}
  (h : InvariantCut σ M) (he : InvariantFrame σ e) (E : RootInduction ρ σ S M)
  {i : D.I}

private theorem center_insert (σ : Γ →* D.datum.Aut) (M : Set D.I) (i : D.I) :
    (originalSystem D σ).center (insert i M) = (originalSystem D σ).center M ⊓
      latticeAnnihilator (AddSubgroup.zmultiples (D.datum.coroot i)) := by
  ext χ
  constructor
  · intro hc
    refine ⟨⟨hc.1, fun j hj => hc.2 j (Set.mem_insert_of_mem _ hj)⟩, ?_⟩
    intro y hy
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (show y.toAdd ∈ AddSubgroup.zmultiples (D.datum.coroot i) from hy)
    have hχ : χ (ofAdd (D.datum.coroot i)) = 1 := hc.2 i (Set.mem_insert _ _)
    rw [← show ofAdd (m • D.datum.coroot i) = y from congrArg ofAdd hm,
      ofAdd_zsmul, map_zpow, hχ, one_zpow]
  · rintro ⟨hc, hx⟩
    refine ⟨hc.1, fun j hj => ?_⟩
    rcases Set.mem_insert_iff.mp hj with rfl | hj
    · exact hx (ofAdd _) (AddSubgroup.mem_zmultiples (D.datum.coroot _))
    · exact hc.2 j hj

include h he E in
theorem transverse_product (hi : i ∉ M) :
    (originalSystem D ρ).center (insert i S) ⊔ (originalSystem D σ).center M =
      (originalSystem D ρ).center S := by
  have hz : ((originalSystem D σ).center (insert i M)).relIndex
      ((originalSystem D σ).center M) = 0 := by
    by_contra hn
    exact hi ((h.flat_le_iff e).mp ((he.center_relIndex_iff he _ _).mp hn) (Set.mem_insert _ _))
  rw [center_insert, original_center_eq, ← latticeAnnihilator_sup] at hz
  have ht := annihilator_cyclic_sup _ _ hz
  rw [← original_center_eq] at ht
  rw [center_insert, inf_comm, sup_comm, ← sup_inf_assoc_of_le _ E.center_le, ht, top_inf_eq]

include he in
theorem transverse_finite (N : h.Interval) (hi : i ∉ M) (hn : i ∈ N.roots)
    (hd : Module.finrank ℝ ((h.spaces e).relative N) = 1) :
    ((h.cuts E).Z N).relIndex ((originalSystem D ρ).center (insert i S)) ≠ 0 := by
  have h₁ : fixedFlat e σ N.roots ≤ fixedFlat e σ (insert i M) :=
    (N.cut.flat_le_iff e).mpr (Set.insert_subset hn ((h.cuts E).contains N))
  have h₂ : fixedFlat e σ (insert i M) < fixedFlat e σ M := by
    refine lt_of_le_not_ge ?_ (fun hh => hi ((h.flat_le_iff e).mp hh (Set.mem_insert _ _)))
    exact fun _ hv => ⟨fun _ ⟨j, hj, hj'⟩ => hv.1 _ ⟨j, Set.mem_insert_of_mem _ hj, hj'⟩, hv.2⟩
  have hs := eq_of_intermediate_line h₁ h₂ hd
  have hf := (he.center_relIndex_iff he _ _).mpr hs.ge
  have hk : (originalSystem D σ).center (insert i M) =
      (originalSystem D σ).center M ⊓ (originalSystem D ρ).center (insert i S) := by
    rw [center_insert, center_insert, ← inf_assoc, inf_eq_left.mpr E.center_le]
  rw [hk] at hf
  refine Subgroup.relIndex_ne_zero_trans hf ?_
  rw [Subgroup.inf_relIndex_right]
  exact mt (Subgroup.relIndex_eq_zero_of_le_right
    (show (originalSystem D ρ).center (insert i S) ≤ (originalSystem D ρ).center S from
      fun _ hx => ⟨hx.1, fun j hj => hx.2 j (Set.mem_insert_of_mem _ hj)⟩)) E.elliptic

/-- Constant value on precisely the nodes containing the transverse root. -/
def rootTable (S : Set D.I) (i : D.I) (z : ℂ) (R : Node S) : ℂ :=
  if i ∈ R.val then z else 0

include he in
theorem evaluate_rootTable (H : (h.cuts E).Centers (h.spaces e)) (N : h.Interval)
    (hi : i ∉ M) (hn : i ∈ N.roots) (hd : Module.finrank ℝ ((h.spaces e).relative N) = 1)
    (z : ℂ) :
    H.coset.evaluate (rootTable (D := D) S i z) N = z := by
  let B : Node S := ⟨insert i S, Set.subset_insert _ _⟩
  have eq : rootTable (D := D) S i z = LeviCoset.incidenceTable B z := by
    funext R
    have hh : B.val ⊆ R.val ↔ i ∈ R.val :=
      Set.insert_subset_iff.trans (and_iff_left R.property)
    rw [rootTable, LeviCoset.incidenceTable, hh]
  rw [eq]
  exact H.coset.evaluate_incidence N B z (Set.insert_subset hn (E.subset.trans
    ((h.cuts E).contains N))) (h.transverse_finite he E N hi hn hd) (h.transverse_product he E hi)

end InvariantCut
end Langlands.Endoscopy.Weighted
