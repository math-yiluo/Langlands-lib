import Langlands.Endoscopy.Weighted.RealLeviCuts
import Langlands.Endoscopy.Weighted.OrdinarySplitting
import Langlands.Endoscopy.Weighted.PairedSplitting
import Langlands.LinearAlgebra.GMFamilyRootGeometry

/-! # The Levi interval inside the real fixed space -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InvariantCut
open Nonstandard GMFamily Classical
open scoped RealInnerProductSpace

variable {Γ : Type*} [Group Γ] {D : BasedDatum} {σ : Γ →* D.datum.Aut} {M S T : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D)

/-- The real fixed space of the reference torus. -/
abbrev ambient (e : V ≃ₗ[ℝ] RealCocharacters D) (σ : Γ →* D.datum.Aut) := fixedFlat e σ ∅

/-- A central subspace in the fixed space itself. -/
def inside (e : V ≃ₗ[ℝ] RealCocharacters D) (σ : Γ →* D.datum.Aut) (S : Set D.I) :
    Submodule ℝ (ambient e σ) := (fixedFlat e σ S).comap (ambient e σ).subtype

theorem map_inside (σ : Γ →* D.datum.Aut) (S : Set D.I) :
    (inside e σ S).map (ambient e σ).subtype = fixedFlat e σ S := by
  apply le_antisymm (Submodule.map_comap_le _ _)
  intro v hv
  exact ⟨⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩, hv, rfl⟩

theorem inside_le_iff (h : InvariantCut σ S) : inside e σ S ≤ inside e σ T ↔ T ⊆ S := by
  rw [← h.flat_le_iff e]
  constructor
  · intro hh
    rw [← map_inside, ← map_inside e σ T]
    exact Submodule.map_mono hh
  · exact fun hh => Submodule.comap_mono hh

variable (h : InvariantCut σ M)

/-- All the interval flats in the ambient space of the relative roots. -/
def fixedSpaces : LeviSpaces h.Interval (ambient e σ) where
  flat A := inside e σ A.roots
  antitone := fun _ B hAB => (B.cut.inside_le_iff e).mpr hAB
  injective := by
    intro A B hab
    exact le_antisymm ((B.cut.inside_le_iff e).mp hab.ge) ((A.cut.inside_le_iff e).mp hab.le)

variable [FiniteDimensional ℝ V]

theorem d_fixedSpaces (L A B : h.Interval) :
    (h.spaces e).d L A B = (h.fixedSpaces e).d L A B :=
  LeviSpaces.d_map _ _ (ambient e σ).subtypeₗᵢ (fun H => (map_inside e σ H.roots).symm) L A B

/-- The Riesz representative of a root restricted to the fixed subspace. -/
def relativeRoot (σ : Γ →* D.datum.Aut) (i : D.I) : ambient e σ :=
  let f : ambient e σ →ₗ[ℝ] ℝ :=
    { toFun := fun w => e w.val (ratMap D.X (D.datum.root i))
      map_add' := by intros; simp
      map_smul' := by intros; simp }
  (InnerProductSpace.toDual ℝ (ambient e σ)).symm f.toContinuousLinearMap

theorem inner_relativeRoot (i : D.I) (w : ambient e σ) :
    ⟪relativeRoot e σ i, w⟫ = e w.val (ratMap D.X (D.datum.root i)) :=
  InnerProductSpace.toDual_symm_apply

/-- A root is recorded once, even when several absolute roots restrict to it. -/
def relativeRoots (σ : Γ →* D.datum.Aut) (S : Set D.I) : Finset (ambient e σ) :=
  (Set.toFinite S).toFinset.image (relativeRoot e σ)

theorem mem_relativeRoots {r : ambient e σ} :
    r ∈ relativeRoots e σ S ↔ ∃ i ∈ S, relativeRoot e σ i = r := by
  simp [relativeRoots]

theorem centralSpace_relativeRoots (σ : Γ →* D.datum.Aut) (S : Set D.I) :
    centralSpace (relativeRoots e σ S) = inside e σ S := by
  ext w
  rw [mem_centralSpace_iff]
  constructor
  · intro hw
    refine ⟨?_, w.property.2⟩
    rintro _ ⟨i, hi, rfl⟩
    exact (inner_relativeRoot e i w).symm.trans (hw _ ((mem_relativeRoots e).mpr ⟨i, hi, rfl⟩))
  · rintro hw _ hr
    obtain ⟨i, hi, rfl⟩ := (mem_relativeRoots e).mp hr
    rw [inner_relativeRoot]
    exact hw.1 _ ⟨i, hi, rfl⟩

theorem leviSpaceOf_relativeRoots (S : Set D.I) (w : ambient e σ) :
    leviSpaceOf (relativeRoots e σ S) w =
      inside e σ (S ∩ {i | e w.val (ratMap D.X (D.datum.root i)) = 0}) := by
  rw [← centralSpace_relativeRoots]
  change centralSpace ((relativeRoots e σ S).filter (fun r => ⟪r, w⟫ = 0)) = _
  congr 1
  ext r
  rw [Finset.mem_filter, mem_relativeRoots, mem_relativeRoots]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, he⟩
    exact ⟨i, ⟨hi, (inner_relativeRoot e i w).symm.trans he⟩, rfl⟩
  · rintro ⟨i, ⟨hi, he⟩, rfl⟩
    exact ⟨⟨i, hi, rfl⟩, (inner_relativeRoot e i w).trans he⟩

theorem isLeviSpace_inside (hS : InvariantCut σ S) (hst : S ⊆ T) :
    IsLeviSpace (relativeRoots e σ T) (inside e σ S) := by
  obtain ⟨v, hv, he⟩ := hS.exists_vector e
  let w : ambient e σ := ⟨v, ⟨by simp [geometricFlat, BasedDatum.roots], hv.2⟩⟩
  refine ⟨w, ?_⟩
  rw [leviSpaceOf_relativeRoots]
  have hz : {i | e w.val (ratMap D.X (D.datum.root i)) = 0} = S := (Set.ext he).symm
  rw [hz, Set.inter_eq_self_of_subset_right hst]

theorem exists_interval (L : h.Interval) (U : Submodule ℝ (ambient e σ))
    (hle : U ≤ (h.fixedSpaces e).flat ⊥) (hU : IsLeviSpace (relativeRoots e σ L.roots) U) :
    ∃ A ≤ L, (h.fixedSpaces e).flat A = U := by
  obtain ⟨w, rfl⟩ := hU
  rw [leviSpaceOf_relativeRoots] at hle ⊢
  have hc := L.cut.inter (of_fixed e w.property)
  exact ⟨⟨_, (hc.inside_le_iff e (T := M)).mp hle, hc⟩, Set.inter_subset_left, rfl⟩

/-- The interval of a fixed Levi, with relative roots for its top member. -/
def row (L : h.Interval) (hr : IsRootSet (relativeRoots e σ L.roots)) :
    LeviRootRow (h.fixedSpaces e) L where
  R := relativeRoots e σ L.roots
  root := hr
  levi := h.isLeviSpace_inside e L.contains
  center := centralSpace_relativeRoots e σ L.roots
  interval := by
    ext U
    have hb : IsLeviSpace (relativeRoots e σ L.roots) ((h.fixedSpaces e).flat ⊥) :=
      h.isLeviSpace_inside e L.contains
    rw [mem_leviSpaces_iff hr hb, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hu => h.exists_interval e L U hu.1 hu.2
    · rintro ⟨A, ha, rfl⟩
      exact ⟨(h.fixedSpaces e).antitone bot_le, A.cut.isLeviSpace_inside e ha⟩

end Langlands.Endoscopy.Weighted.InvariantCut
