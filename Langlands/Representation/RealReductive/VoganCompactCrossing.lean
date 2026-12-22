import Langlands.Representation.RealReductive.VoganRootSums

/-! # The compact direction gained in a change of polarization -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Module
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan
variable (C : VoganCartan R) {S T : Set (Module.Dual ℂ C.complexLie)}
local notation "W" => Module.Dual ℂ C.complexLie
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan

theorem rootSum_inter (S T : Set W) : C.rootSum (S ∩ T) = C.rootSum S ⊓ C.rootSum T := by
  have he : C.rootSum S = C.rootSum (S ∩ T) ⊔ C.rootSum (S \ T) := by
    have h : S = (S ∩ T) ∪ (S \ T) := by ext; simp
    exact (congrArg C.rootSum h).trans iSup_union
  have hd : Disjoint (C.rootSum (S \ T)) (C.rootSum T) :=
    C.disjoint_rootSum (Set.disjoint_left.mpr fun _ ha hb => ha.2 hb)
  rw [he,sup_inf_assoc_of_le _ (C.rootSum_mono Set.inter_subset_right),hd.eq_bot,sup_bot_eq]

theorem thetaWeight_involutive : Function.Involutive C.thetaWeight := by
  intro α
  apply LinearMap.ext
  intro X
  let Y : C.complexLie := ⟨θ X,C.lieCartan_mem_complexLie X.2⟩
  exact congrArg α (show (⟨θ Y,C.lieCartan_mem_complexLie Y.2⟩ : C.complexLie) = X from
    Subtype.ext (R.complexLieCartan_involutive X))

theorem theta_mem_rootSum {x : L} (hx : x ∈ C.rootSum S) :
    θ x ∈ C.rootSum (C.thetaWeight '' S) := by
  suffices C.rootSum S ≤ (C.rootSum (C.thetaWeight '' S)).comap (θ).toLinearEquiv.toLinearMap from
    this hx
  exact C.rootSum_le fun α ha _ hz => C.rootSpace_le_sum (Set.mem_image_of_mem _ ha)
    (theta_mem_rootSpace hz)

/-- The compact part of the sum of the indicated weight spaces. -/
def compactRootSum (S : Set W) : Submodule ℂ (L) := C.rootSum S ⊓ R.kAlgebra.toSubmodule

/-- Only weights whose theta partners are present can contribute to the compact part. -/
theorem compactRootSum_le (h : ∀ α ∈ S, C.thetaWeight α ∈ S → α ∈ T) :
    C.compactRootSum S ≤ C.compactRootSum T := by
  rintro x ⟨hx,hk⟩
  refine ⟨?_,hk⟩
  have hi : S ∩ (C.thetaWeight '' S) ⊆ T := by
    rintro _ ⟨ha,α,hα,rfl⟩
    exact h _ ha (by rw [C.thetaWeight_involutive α]; exact hα)
  apply C.rootSum_mono hi
  rw [C.rootSum_inter]
  exact ⟨hx, R.mem_kAlgebra_iff_complexLieCartan.mp hk ▸ C.theta_mem_rootSum hx⟩

theorem compactRootSum_mono (h : S ⊆ T) : C.compactRootSum S ≤ C.compactRootSum T :=
  C.compactRootSum_le fun _ ha _ => h ha

private theorem sup_shift (M : Submodule ℂ (L)) (x y : L) (hy : y ∈ M) :
    (ℂ ∙ x) ⊔ M = (ℂ ∙ (x+y)) ⊔ M := by
  refine le_antisymm (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_) le_sup_right)
    (sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_) le_sup_right)
  · exact Submodule.mem_sup.mpr ⟨x+y,Submodule.mem_span_singleton_self _, -y,M.neg_mem hy,
      add_neg_cancel_right x y⟩
  exact Submodule.mem_sup.mpr ⟨x,Submodule.mem_span_singleton_self _,y,hy,rfl⟩

theorem compactRootSum_insert {β : W} (hb : C.IsRoot β) (ht : C.thetaWeight β ∈ S)
    {F : L} (hf : F ∈ C.rootSpace β) (hne : F ≠ 0) :
    C.compactRootSum (insert β S) = C.compactRootSum S ⊔ (ℂ ∙ (F + θ F)) := by
  have hm := C.rootSpace_le_sum ht (theta_mem_rootSpace hf)
  have hk : (ℂ ∙ (F + θ F)) ≤ R.kAlgebra.toSubmodule := by
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    apply R.mem_kAlgebra_iff_complexLieCartan.mpr
    rw [map_add,R.complexLieCartan_involutive F,add_comm]
  unfold compactRootSum
  rw [C.rootSum_insert,eq_span_singleton_of_mem_of_finrank_eq_one hb.finrank_eq_one hf hne,
    sup_shift _ _ _ hm,sup_inf_assoc_of_le _ hk,sup_comm]

end VoganCartan

namespace VoganCharacterData
variable (γ : VoganCharacterData R) {S : Set (Module.Dual ℂ γ.cartan.complexLie)}
  (h : γ.rootArrangement.Chamber S) {α : Module.Dual ℂ γ.cartan.complexLie} (ha : α ∈ S)
  (ht : -γ.cartan.thetaWeight α ∈ S \ {α})
local notation "C" => γ.cartan
local notation "L" => R.complexLieAlgebra
local notation "θ" => R.complexLieCartan
local notation "T" => RootArrangement.cross S α

include h ha ht in
theorem compactRootSum_remove : (C).compactRootSum (S \ {α}) = (C).compactRootSum S := by
  have hr : (C).IsRoot α := h.subset ha
  refine le_antisymm ((C).compactRootSum_mono Set.sdiff_subset) ((C).compactRootSum_le ?_)
  intro β hb hb'
  refine ⟨hb,fun he => ?_⟩
  exact ((h.neg_mem hr.thetaWeight).mp ht.1) ((show β = α from he) ▸ hb')

include h ha ht in
theorem compactRootSum_cross {F : L} (hf : F ∈ (C).rootSpace (-α)) (hne : F ≠ 0) :
    (C).compactRootSum (T) = (C).compactRootSum S ⊔ (ℂ ∙ (F + θ F)) ∧
    F + θ F ∉ (C).rootSum S := by
  have hr : (C).IsRoot α := h.subset ha
  have he : (C).thetaWeight (-α) = -(C).thetaWeight α := rfl
  have ht' : (C).thetaWeight (-α) ∈ S \ {α} := he.symm ▸ ht
  refine ⟨((C).compactRootSum_insert hr.neg ht' hf hne).trans ?_,?_⟩
  · rw [γ.compactRootSum_remove h ha ht]
  intro hm
  have hs : F ∈ (C).rootSum S := by
    have := ((C).rootSum S).sub_mem hm
      ((C).rootSpace_le_sum ht'.1 (VoganCartan.theta_mem_rootSpace hf))
    rwa [add_sub_cancel_right] at this
  have hd := (C).disjoint_sum_of_not_mem (show -α ∉ S from fun e => (h.neg_mem hr).mp e ha)
  exact hne (Submodule.disjoint_def.mp hd F hf hs)

include h ha ht in
theorem compactRootSum_finrank_cross :
    finrank ℂ ((C).compactRootSum (T)) = finrank ℂ ((C).compactRootSum S) + 1 := by
  have hr : (C).IsRoot α := h.subset ha
  obtain ⟨F,hf,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.neg.2
  obtain ⟨he,hn⟩ := γ.compactRootSum_cross h ha ht hf hne
  rw [he]
  exact Submodule.finrank_sup_span_singleton (fun e => hn e.1)

theorem neg_theta_mem_shared (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
    (hs : α ∈ γ.splitFirst P hp) (hn : α ∉ γ.compactFirst P hp)
    (hu : γ.splitFirst P hp ∩ γ.compactFirst P hp ⊆ S) :
    -γ.cartan.thetaWeight α ∈ S \ {α} := by
  have he := γ.neg_theta_common P hp hs hn
  exact ⟨hu he,fun e => hn ((show -γ.cartan.thetaWeight α = α from e) ▸ he.2)⟩

end VoganCharacterData
end Langlands.RealReductive
