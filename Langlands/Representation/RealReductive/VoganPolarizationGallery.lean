import Langlands.Representation.RealReductive.VoganRootArrangement
import Langlands.Representation.RealReductive.VoganThetaRoots
import Langlands.Representation.RealReductive.ParabolicCartanRho
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # The gallery between the split and compact orderings -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open RealReductiveGroup
universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

open private isCartanRoot_neg from Langlands.Representation.RealReductive.CartanRootMultiplicity

theorem VoganCartan.IsRoot.neg {C : VoganCartan R} {α : Module.Dual ℂ C.complexLie}
    (ha : C.IsRoot α) : C.IsRoot (-α) := by
  rw [C.isRoot_iff]
  exact isCartanRoot_neg R C.thetaStable ((C.isRoot_iff α).mp ha)

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R)
  (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "W" => Module.Dual ℂ γ.cartan.complexLie

/-- The arrangement in the underlying real vector space of the complex dual. -/
def rootArrangement : RootArrangement W where
  roots := {α | (C).IsRoot α}
  finite := γ.finiteRoots
  neg := fun ha => VoganCartan.IsRoot.neg ha
  reduced := by
    intro α β r ha hb he
    have h := R.hasReducedCartanRoots (C).thetaStable (((C).isRoot_iff α).mp ha)
      (((C).isRoot_iff β).mp hb) (r := r) (by rw [he]; rfl)
    rcases h with h | h
    · exact Or.inl ((C).restrictWeight_bijective.1 h)
    exact Or.inr ((C).restrictWeight_bijective.1 h)

/-- Evaluation at the regular split element. -/
def splitDegree : Module.Dual ℝ W where
  toFun α := (α ((C).ofReal (P.splitToCartan hp P.regularElement))).re
  map_add' _ _ := rfl
  map_smul' r α := by simp

/-- Compact degree as a real linear functional. -/
def compactDegree : Module.Dual ℝ W where
  toFun := γ.rootDegree
  map_add' α β := by simp [rootDegree,add_comm]
  map_smul' r α := by simp [rootDegree]

local notation "p" => γ.splitDegree P hp
local notation "q" => γ.compactDegree

open ParabolicPair in
theorem restriction_isRoot {α : W} (ha : (C).IsRoot α)
    (hn : P.restrictedRoot hp ((C).restrictWeight α) ≠ 0) :
    P.IsRoot (P.restrictedRoot hp ((C).restrictWeight α)) := by
  have hr := ((C).isRoot_iff α).mp ha
  obtain ⟨X,hX,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr.2
  obtain ⟨Y,Z,rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
  have he := lie_parts_of_mem_cartanRootSpace hp (C).thetaStable hr hX
  have hy := mem_rootSpace_of_lie hp fun H => (he H).1
  have hz := mem_rootSpace_of_lie hp fun H => (he H).2
  refine ⟨hn, fun hb => hne ?_⟩
  rw [hb,Submodule.mem_bot] at hy hz
  simp [show Y = 0 from Subtype.ext hy,show Z = 0 from Subtype.ext hz]

theorem imaginary_iff_splitDegree_zero {α : W} (ha : (C).IsRoot α) :
    (C).IsImaginaryRoot α ↔ (p) α = 0 := by
  constructor
  · intro hi
    let X : (C).splitLie := ⟨_,ParabolicPair.inclusion_mem_cartan_pSpace hp P.regularElement⟩
    change (α ((C).ofReal ⟨X,X.2.1⟩)).re = 0
    rw [hi.2 X,Complex.zero_re]
  · intro h
    have hz : P.restrictedRoot hp ((C).restrictWeight α) = 0 := by
      by_contra hn
      exact P.isRoot_apply_regularElement_ne_zero (γ.restriction_isRoot P hp ha hn) h
    refine ⟨ha,fun X => ?_⟩
    let Y : P.splitPart := ⟨(X : R.lieAlgebra),hp ▸ Submodule.mem_map_of_mem X.2⟩
    exact Complex.ext (LinearMap.congr_fun hz Y) (ha.im_eq_zero X)

/-- Positive system giving priority to the real parabolic. -/
def splitFirst : Set W := {α | (C).IsRoot α ∧ (0 < (p) α ∨ (p) α = 0 ∧ 0 < (q) α)}

/-- Positive system giving priority to the theta-stable parabolic. -/
def compactFirst : Set W := {α | (C).IsRoot α ∧ (0 < (q) α ∨ (q) α = 0 ∧ 0 < (p) α)}

theorem splitFirst_chamber : γ.rootArrangement.Chamber (γ.splitFirst P hp) :=
  γ.rootArrangement.chamber_lex (p) (q) fun _ ha h =>
    γ.rootDegree_ne_zero_of_imaginary ((γ.imaginary_iff_splitDegree_zero P hp ha).mpr h)

theorem compactFirst_chamber : γ.rootArrangement.Chamber (γ.compactFirst P hp) :=
  γ.rootArrangement.chamber_lex (q) (p) fun _ ha h e =>
    γ.rootDegree_ne_zero_of_imaginary ((γ.imaginary_iff_splitDegree_zero P hp ha).mpr e) h

local notation "S" => γ.splitFirst P hp
local notation "T" => γ.compactFirst P hp

theorem disputed_signs {α : W} (hs : α ∈ S) (ht : α ∉ T) :
    0 < (p) α ∧ (q) α < 0 := by
  have hn : ¬ 0 < (q) α := fun h => ht ⟨hs.1,Or.inl h⟩
  have h := hs.2.resolve_right fun e => hn e.2
  exact ⟨h,lt_of_le_of_ne (le_of_not_gt hn) fun e => ht ⟨hs.1,Or.inr ⟨e,h⟩⟩⟩

theorem neg_theta_common {α : W} (hs : α ∈ S) (ht : α ∉ T) :
    -(C).thetaWeight α ∈ (S) ∩ (T) := by
  obtain ⟨ha,hb⟩ := γ.disputed_signs P hp hs ht
  have hr := hs.1.thetaWeight.neg
  have he : (p) ((C).thetaWeight α) = -(p) α := by
    let X : (C).splitLie := ⟨_,ParabolicPair.inclusion_mem_cartan_pSpace hp P.regularElement⟩
    exact congrArg Complex.re ((C).thetaWeight_split α X)
  have hf : (q) ((C).thetaWeight α) = (q) α :=
    congrArg (fun z : ℂ => -z.im) ((C).thetaWeight_compact α ((C).compactDual γ.weight))
  exact ⟨⟨hr,Or.inl (by rw [map_neg,he,neg_neg]; exact ha)⟩,
    ⟨hr,Or.inl (by rw [map_neg,hf]; exact neg_pos.mpr hb)⟩⟩

theorem disputed_coroot_negative {ν : P.ComplexDual} (hv : γ.HasSplitExponent P.splitPart ν)
    (hn : ∀ β ∈ P.positiveRoots, ∀ Y, P.IsTraceDual β Y → (ν Y).re ≤ 0)
    {α : W} (hs : α ∈ S) (ht : α ∉ T)
    {H : (C).complexLie} (hH : (C).IsCoroot α H) : (γ.weight H).re < 0 := by
  obtain ⟨ha,hb⟩ := γ.disputed_signs P hp hs ht
  let β := P.restrictedRoot hp ((C).restrictWeight α)
  have hpos : 0 < β P.regularElement := ha
  have hne : β ≠ 0 := fun h => hpos.ne' (LinearMap.congr_fun h P.regularElement)
  let X := (C).splitDual α
  let Y : P.splitPart := ⟨(X : R.lieAlgebra),hp ▸ Submodule.mem_map_of_mem X.2⟩
  have hdual : P.IsTraceDual β Y := by
    intro Z
    let Z' : (C).splitLie := ⟨_,ParabolicPair.inclusion_mem_cartan_pSpace hp Z⟩
    have he := (C).trace_splitDual α Z'
    rw [R.lieAlgebraTraceForm_apply] at he
    exact he
  have hspl := hn β ⟨γ.restriction_isRoot P hp hs.1 hne,hpos⟩ Y hdual
  have he : ν Y = γ.weight ((C).ofReal ⟨X,X.2.1⟩) := (hv.choose_spec X).1
  rw [he] at hspl
  obtain ⟨c,hc,rfl⟩ := hs.1.coroot_pos_smul hH
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_neg_of_pos_of_neg hc
  have hcomp := γ.compactWeight_rootDual α
  rw [VoganCartan.compactWeight,LinearMap.comp_apply,VoganCartan.rootDual,map_add,
    (C).compactProjection_of_split,map_smul,(C).compactProjection_of_compact,zero_add] at hcomp
  rw [VoganCartan.rootDual,map_add,hcomp,Complex.add_re,Complex.ofReal_re]
  exact add_neg_of_nonpos_of_neg hspl hb

end VoganCharacterData
end Langlands.RealReductive
