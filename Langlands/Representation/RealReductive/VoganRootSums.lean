import Langlands.Representation.RealReductive.VoganPolarizationGallery

/-! # Lie algebras and ideals from Cartan root sums -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan
variable (C : VoganCartan R)
local notation "W" => Module.Dual ℂ C.complexLie
local notation "L" => R.complexLieAlgebra

/-- Sum of the indicated weight spaces, allowing the zero weight. -/
def rootSum (S : Set W) : Submodule ℂ L := ⨆ α ∈ S, C.rootSpace α

variable {S T U : Set (Module.Dual ℂ C.complexLie)} {α β : Module.Dual ℂ C.complexLie}

theorem rootSpace_le_sum (ha : α ∈ S) : C.rootSpace α ≤ C.rootSum S :=
  le_iSup_of_le α (le_iSup_of_le ha le_rfl)

theorem rootSum_le {M : Submodule ℂ L} (h : ∀ α ∈ S, C.rootSpace α ≤ M) : C.rootSum S ≤ M :=
  iSup_le fun α => iSup_le (h α)

theorem rootSum_mono (h : S ⊆ T) : C.rootSum S ≤ C.rootSum T :=
  C.rootSum_le fun _ ha => C.rootSpace_le_sum (h ha)

theorem rootSum_insert (α : W) (S : Set W) :
    C.rootSum (insert α S) = C.rootSpace α ⊔ C.rootSum S := iSup_insert

theorem rootSum_zero_insert (S : Set W) :
    C.rootSum (insert 0 S) = C.complexLie ⊔ C.rootSum S := by
  rw [C.rootSum_insert,C.rootSpace_zero]

theorem indep_rootSpace : iSupIndep C.rootSpace := by
  have hi := (R.iSupIndep_cartanRootSpace C.thetaStable.1).comp C.restrictWeight_bijective.1
  have he : C.rootSpace = (R.cartanRootSpace C.lie) ∘ C.restrictWeight := funext C.rootSpace_eq
  rw [he]
  exact hi

theorem disjoint_rootSum (h : Disjoint S T) : Disjoint (C.rootSum S) (C.rootSum T) :=
  C.indep_rootSpace.disjoint_biSup_biSup h

theorem disjoint_sum_of_not_mem (ha : α ∉ S) : Disjoint (C.rootSpace α) (C.rootSum S) :=
  C.indep_rootSpace.disjoint_biSup ha

theorem rootSpace_lie {x y : L} (hx : x ∈ C.rootSpace α) (hy : y ∈ C.rootSpace β) :
    ⁅x,y⁆ ∈ C.rootSpace (α+β) := by
  intro H
  rw [leibniz_lie,hx H,hy H,smul_lie (R := ℂ),lie_smul (R := ℂ) (β H) x y,
    LinearMap.add_apply,add_smul]

theorem rootSum_lie (h : ∀ α ∈ S, ∀ β ∈ T, C.rootSpace (α+β) ≠ ⊥ → α+β ∈ U)
    {x y : L} (hx : x ∈ C.rootSum S) (hy : y ∈ C.rootSum T) : ⁅x,y⁆ ∈ C.rootSum U := by
  suffices C.rootSum T ≤ (C.rootSum U).comap (LieAlgebra.ad ℂ (L) x : Module.End ℂ (L)) from
    this hy
  apply C.rootSum_le
  intro β hb b hβ
  change ⁅x,b⁆ ∈ C.rootSum U
  rw [← lie_skew,Submodule.neg_mem_iff]
  suffices C.rootSum S ≤ (C.rootSum U).comap (LieAlgebra.ad ℂ (L) b : Module.End ℂ (L)) from
    this hx
  apply C.rootSum_le
  intro α ha a hα
  change ⁅b,a⁆ ∈ C.rootSum U
  rw [← lie_skew,Submodule.neg_mem_iff]
  have hm := C.rootSpace_lie hα hβ
  by_cases he : C.rootSpace (α+β) = ⊥
  · rw [he,Submodule.mem_bot] at hm
    rw [hm]; exact Submodule.zero_mem _
  exact C.rootSpace_le_sum (h α ha β hb he) hm

/-- A nonnegative weight set and its strictly positive subset for one real functional. -/
def Cut (B N : Set W) : Prop :=
  ∃ f : Module.Dual ℝ W,
    (∀ α, α ∈ B ↔ (α = 0 ∨ C.IsRoot α) ∧ 0 ≤ f α) ∧
    (∀ α, α ∈ N ↔ C.IsRoot α ∧ 0 < f α)

namespace Cut
variable {C} {B N : Set (Module.Dual ℂ C.complexLie)} (h : C.Cut B N)

include h in
theorem subset : N ⊆ B := by
  obtain ⟨_,hb,hn⟩ := h
  intro α ha
  obtain ⟨ha,hp⟩ := (hn α).mp ha
  exact (hb α).mpr ⟨Or.inr ha,hp.le⟩

include h in
theorem lie_mem {x y : L} (hx : x ∈ C.rootSum B) (hy : y ∈ C.rootSum B) :
    ⁅x,y⁆ ∈ C.rootSum B := by
  obtain ⟨_,hb,_⟩ := h
  refine C.rootSum_lie (fun α ha β hβ he => (hb _).mpr ⟨?_,?_⟩) hx hy
  · exact or_iff_not_imp_left.mpr fun hne => ⟨hne,he⟩
  rw [map_add]
  exact add_nonneg ((hb α).mp ha).2 ((hb β).mp hβ).2

include h in
theorem lie_mem_positive {x y : L} (hx : x ∈ C.rootSum B) (hy : y ∈ C.rootSum N) :
    ⁅x,y⁆ ∈ C.rootSum N := by
  obtain ⟨f,hb,hn⟩ := h
  refine C.rootSum_lie (S := B) (T := N) (U := N) ?_ hx hy
  intro α ha β hβ he
  have hp : 0 < f (α+β) := by
    rw [map_add]
    exact add_pos_of_nonneg_of_pos ((hb α).mp ha).2 ((hn β).mp hβ).2
  exact (hn _).mpr ⟨⟨fun hz => hp.ne (by rw [hz,map_zero]),he⟩,hp⟩

/-- The subalgebra of the nonnegative weights. -/
def lie : LieSubalgebra ℂ (L) where
  toSubmodule := C.rootSum B
  lie_mem' := h.lie_mem

end Cut
end VoganCartan

namespace VoganCharacterData
variable (γ : VoganCharacterData R)
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
variable {S : Set (Module.Dual ℂ γ.cartan.complexLie)} (h : γ.rootArrangement.Chamber S)

include h in
theorem chamberCut : γ.cartan.Cut (insert 0 S) S := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,fun α => ?_,he⟩
  constructor
  · rintro (rfl|ha)
    · exact ⟨Or.inl rfl,by rw [map_zero]⟩
    exact ⟨Or.inr ((he _).mp ha).1,((he _).mp ha).2.le⟩
  · rintro ⟨(rfl|hr),hl⟩
    · exact Or.inl rfl
    exact Or.inr ((he α).mpr ⟨hr,lt_of_le_of_ne hl (hf α hr).symm⟩)

include h in
theorem wallCut {α : W} (ha : α ∈ S) (hw : RootArrangement.Wall S α) :
    γ.cartan.Cut (insert (-α) (insert 0 S)) (S \ {α}) := by
  obtain ⟨f,hf,hpos⟩ := hw
  have hnn (β) (hb : β ∈ S) : 0 ≤ f β := by
    by_cases he : β = α
    · rw [he,hf]
    exact (hpos β hb he).le
  have hn (β) (hr : γ.cartan.IsRoot β) (hb : β ∉ S) (hl : 0 ≤ f β) : β = -α := by
    have he : -β = α := by
      by_contra hh
      have hlt := hpos _ ((h.neg_mem hr).mpr hb) hh
      rw [map_neg,neg_pos] at hlt
      exact hlt.not_ge hl
    rw [← he,neg_neg]
  refine ⟨f,fun β => ?_,fun β => ?_⟩
  · constructor
    · rintro (rfl|rfl|hb)
      · exact ⟨Or.inr (γ.rootArrangement.neg (h.subset ha)),by rw [map_neg,hf,neg_zero]⟩
      · exact ⟨Or.inl rfl,by rw [map_zero]⟩
      exact ⟨Or.inr (h.subset hb),hnn β hb⟩
    · rintro ⟨(rfl|hr),hl⟩
      · exact Or.inr (Or.inl rfl)
      by_cases hb : β ∈ S
      · exact Or.inr (Or.inr hb)
      exact Or.inl (hn β hr hb hl)
  · constructor
    · exact fun hb => ⟨h.subset hb.1,hpos _ hb.1 hb.2⟩
    · rintro ⟨hr,hp⟩
      refine ⟨?_,fun he => hp.ne' (by rw [show β = α from he,hf])⟩
      by_contra hb
      exact hp.ne' (by rw [hn β hr hb hp.le,map_neg,hf,neg_zero])

end VoganCharacterData
end Langlands.RealReductive
