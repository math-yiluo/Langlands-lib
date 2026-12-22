import Langlands.Representation.RealReductive.VoganRootSums
import Mathlib.Tactic.Module

/-! # Half-sums of positive roots on a wall coroot -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup Module
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCartan
variable (C : VoganCartan R) {S : Set (Module.Dual ℂ C.complexLie)}
local notation "W" => Module.Dual ℂ C.complexLie
local notation "L" => R.complexLieAlgebra

/-- The half-sum over a set of weights. -/
def positiveRho (S : Set W) : W := (2 : ℂ)⁻¹ • ∑ᶠ α ∈ S, α

theorem positiveRho_insert {α : W} (ha : α ∉ S) (hf : S.Finite) :
    C.positiveRho (insert α S) = (2 : ℂ)⁻¹ • α + C.positiveRho S := by
  unfold positiveRho
  rw [finsum_mem_insert _ ha hf,smul_add]

theorem rootSum_basis (hf : S.Finite) (hr : ∀ α ∈ S, C.IsRoot α) :
    ∃ b : Module.Basis hf.toFinset ℂ (C.rootSum S),
      ∀ α : hf.toFinset, (b α : L) ∈ C.rootSpace α := by
  classical
  have hr' (α : hf.toFinset) := hr _ (hf.mem_toFinset.mp α.2)
  choose v hv hn using fun α : hf.toFinset => Submodule.exists_mem_ne_zero_of_ne_bot (hr' α).2
  have hi : iSupIndep (fun α : hf.toFinset => C.rootSpace α) :=
    C.indep_rootSpace.comp Subtype.val_injective
  have hlin : LinearIndependent ℂ v := hi.linearIndependent _ hv hn
  have he : Submodule.span ℂ (Set.range v) = C.rootSum S := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (C.rootSum_le ?_)
    · rintro _ ⟨α,rfl⟩
      exact C.rootSpace_le_sum (hf.mem_toFinset.mp α.2) (hv α)
    intro α ha x hx
    let i : hf.toFinset := ⟨α,hf.mem_toFinset.mpr ha⟩
    let y : C.rootSpace α := ⟨v i,hv i⟩
    have hy : y ≠ 0 := fun he => hn i (congrArg Subtype.val he)
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp (hr α ha).finrank_eq_one ⟨x,hx⟩
    have heq : c • v i = x := congrArg Subtype.val hc
    rw [← heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨(Module.Basis.span hlin).map (LinearEquiv.ofEq _ _ he),fun α => ?_⟩
  rw [Module.Basis.map_apply,Module.Basis.span_apply]
  exact hv α

theorem trace_rootSum (hf : S.Finite) (hr : ∀ α ∈ S, C.IsRoot α) (H : C.complexLie)
    (f : Module.End ℂ (C.rootSum S)) (he : ∀ x, (f x : L) = ⁅(H : L),(x : L)⁆) :
    LinearMap.trace ℂ _ f = 2 * C.positiveRho S H := by
  classical
  obtain ⟨b,hb⟩ := C.rootSum_basis hf hr
  rw [positiveRho,LinearMap.smul_apply,smul_eq_mul,← mul_assoc,
    mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),one_mul,finsum_mem_eq_finite_toFinset_sum _ hf,
    ← Finset.sum_attach,LinearMap.sum_apply,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace]
  refine Finset.sum_congr rfl fun α _ => ?_
  have h : f (b α) = α.val H • b α := Subtype.ext ((he _).trans (hb α H))
  simp [Matrix.diag_apply,LinearMap.toMatrix_apply,h]

namespace Cut
variable {C} {B N : Set (Module.Dual ℂ C.complexLie)} (h : C.Cut B N)

/-- Adjoint action on the strictly positive weight spaces. -/
def positiveAd (X : L) (hx : X ∈ C.rootSum B) : Module.End ℂ (C.rootSum N) :=
  (LieAlgebra.ad ℂ (L) X : Module.End ℂ (L)).restrict (fun _ hy => h.lie_mem_positive hx hy)

include h in
theorem positiveRho_bracket (hf : N.Finite) (H : C.complexLie)
    {X Y : L} (hx : X ∈ C.rootSum B) (hy : Y ∈ C.rootSum B) (he : (H : L) = ⁅X,Y⁆) :
    C.positiveRho N H = 0 := by
  have hr (α) (ha : α ∈ N) : C.IsRoot α := ((h.choose_spec.2 α).mp ha).1
  have ht := C.trace_rootSum hf hr H ⁅h.positiveAd X hx,h.positiveAd Y hy⁆ (by
    intro Z
    change ⁅X,⁅Y,(Z : L)⁆⁆ - ⁅Y,⁅X,(Z : L)⁆⁆ = _
    rw [he,leibniz_lie,add_sub_cancel_right])
  rw [LinearMap.trace_lie] at ht
  exact (mul_eq_zero.mp ht.symm).resolve_left (by norm_num)

end Cut
end VoganCartan

namespace VoganCharacterData
variable (γ : VoganCharacterData R) {S : Set (Module.Dual ℂ γ.cartan.complexLie)}
  (h : γ.rootArrangement.Chamber S) {α : Module.Dual ℂ γ.cartan.complexLie} (ha : α ∈ S)
local notation "C" => γ.cartan
local notation "T" => RootArrangement.cross S α

include h ha in
theorem positiveRho_remove :
    (C).positiveRho S = (2 : ℂ)⁻¹ • α + (C).positiveRho (S \ {α}) := by
  have he : insert α (S \ {α}) = S := by ext; simp; grind
  exact (congrArg (C).positiveRho he.symm).trans
    ((C).positiveRho_insert (fun he => he.2 rfl) h.finite.sdiff)

include h ha in
theorem positiveRho_cross : (C).positiveRho (T) = (C).positiveRho S - α := by
  have hn : -α ∉ S := fun e => ((h.neg_mem (h.subset ha)).mp e) ha
  rw [RootArrangement.cross,(C).positiveRho_insert (fun he => hn he.1) h.finite.sdiff,
    γ.positiveRho_remove h ha]
  module

include h ha in
theorem positiveRho_wall (hw : RootArrangement.Wall S α) {H : (C).complexLie}
    (hH : (C).IsCoroot α H) : (C).positiveRho S H = 1 ∧ (C).positiveRho (T) H = -1 := by
  obtain ⟨X,hx,Y,hy,he⟩ := hH.2
  have hz := (γ.wallCut h ha hw).positiveRho_bracket h.finite.sdiff H
    ((C).rootSpace_le_sum (Or.inr (Or.inr ha)) hx)
    ((C).rootSpace_le_sum (Or.inl rfl) hy) he
  rw [γ.positiveRho_cross h ha,γ.positiveRho_remove h ha,LinearMap.sub_apply,
    LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hz,hH.1]
  norm_num

end VoganCharacterData
end Langlands.RealReductive
