import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.RealReductive.CompactLieCompleteReducibility
import Langlands.Representation.RealReductive.VoganLieCompact
import Langlands.Representation.RealReductive.VoganMaximalCompactTorus
import Langlands.Representation.RealReductive.VoganCompactRegular

/-! # Regular flags from real compact Cartans -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra RealReductiveGroup Zuckerman VoganThetaParabolic
open scoped TensorProduct
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)

theorem compactConj_val (x : R.kAlgebra) :
    ((compactConj R x : R.kAlgebra) : R.complexLieAlgebra) = -R.complexDagger x := by
  have h : x.val ∈ R.kAlgebra.toSubmodule := x.property
  change R.complexLieConj x.val = -R.complexDagger x.val
  rw [R.kAlgebra_toSubmodule_eq_span] at h
  generalize x.val = y at h ⊢
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨X,hX,rfl⟩ := h
    have he : R.daggerLie X = -X := Subtype.ext (R.mem_realKAlgebra.mp hX)
    change R.complexLieConj ((1 : ℂ) ⊗ₜ[ℝ] X) = -R.complexDagger ((1 : ℂ) ⊗ₜ[ℝ] X)
    rw [complexLieConj_tmul,R.complexDagger_tmul,he,TensorProduct.tmul_neg,neg_neg]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,hx,hy,map_add,neg_add]
  | smul c x _ hx => rw [complexLieConj_smul,hx,R.complexDagger_smul,smul_neg]

/-- A Cartan with its compact adjoint weight basis and a regular
    direction in the imaginary multiple of the real compact form. -/
structure CompactFlag where
  H : LieSubalgebra ℂ R.kAlgebra
  split : IsSplitCartan H
  basis : WeightBasis H
  bar_mem : ∀ t : H, compactConj R t ∈ H
  Y : H
  regular : IsRealRegular H Y
  anti : compactConj R Y = -Y.val

/-- The flag can be chosen through any commuting family in the real compact algebra. -/
theorem exists_compactFlag (s : Set R.realKAlgebra) (hs : ∀ X ∈ s, ∀ Y ∈ s, ⁅X,Y⁆ = 0) :
    ∃ F : CompactFlag R, ∀ X ∈ s, ∀ z : ℂ, R.compactTmul z X ∈ F.H := by
  obtain ⟨T,ha,ht,hm⟩ := R.exists_compact_cartan s hs
  let H := R.compactComplexification T ha
  have hd (x : H) : ∃ y : H, compactCartanEmbedding H y = R.complexDagger (compactCartanEmbedding H x) := by
    obtain ⟨y,hy,he⟩ := R.compactComplexification_dagger T ha x.property
    exact ⟨⟨y,hy⟩,he⟩
  have hb (x : H) : compactConj R x ∈ H := by
    obtain ⟨y,hy⟩ := hd x
    have he : compactConj R x = -y.val := Subtype.ext ((compactConj_val R x).trans (congrArg Neg.neg hy.symm))
    rw [he]
    exact H.neg_mem y.property
  let _ := R.hasCentralRadical_kAlgebra
  have hc : IsSplitCartan H := splitCartanOfReductive _ H (R.compactComplexification_isCartan T ha ht)
  obtain ⟨B⟩ := hc.nonempty_weightBasis
  obtain ⟨Y,hy,hr⟩ := exists_regular_direction H hd
  have hy' : compactConj R Y = -Y.val :=
    Subtype.ext ((compactConj_val R Y).trans (congrArg Neg.neg ((mem_selfAdjointCartanPart H Y).mp hy)))
  have hreg : IsRealRegular H Y := by
    intro χ hn hw
    refine hr (weightForm hw) (fun h => hn (congrArg DFunLike.coe h)) ?_
    obtain ⟨x,hx,hne⟩ := exists_ne_zero_of_weightSpace_ne_bot hw
    refine fun h => hne (show x ∈ (⊥ : Submodule ℂ R.kAlgebra) from ?_)
    rw [← h]
    rw [LieModule.mem_weightSpace] at hx
    exact hx
  exact ⟨⟨H,hc,B,hb,Y,hreg,hy'⟩,fun X hX z => R.compactTmul_mem_complexification T ha z X (hm X hX)⟩

theorem nonempty_compactFlag : Nonempty (CompactFlag R) :=
  (exists_compactFlag R ∅ (by simp)).nonempty

end Langlands.RealReductive.VoganLieResolution
