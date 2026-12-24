import Langlands.Representation.RealReductive.VoganImaginaryLift

/-! # Root spaces of the cuspidal induction map -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R) (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "W" => Module.Dual ℂ γ.cartan.complexLie

/-- The imaginary roots selected by the compact degree. -/
def imaginaryPositive : Set W := {α | (C).IsImaginaryRoot α ∧ 0 < γ.compactDegree α}

theorem splitFirst_eq : γ.splitFirst P hp = γ.splitPositive P hp ∪ γ.imaginaryPositive := by
  ext α
  constructor
  · rintro ⟨ha,h|⟨h,k⟩⟩
    · exact Or.inl ⟨ha,h⟩
    exact Or.inr ⟨(γ.imaginary_iff_splitDegree_zero P hp ha).mpr h,k⟩
  · rintro (⟨ha,h⟩|⟨ha,k⟩)
    · exact ⟨ha,Or.inl h⟩
    exact ⟨ha.1,Or.inr ⟨(γ.imaginary_iff_splitDegree_zero P hp ha.1).mp ha,k⟩⟩

include hp in
theorem parabolic_sub_projection_mem (X : P.complexParabolicLie) :
    X.val - P.zeroLeviRealization.complexInclusion (P.zeroProjectionLie X) ∈
      (C).complexLie ⊔ P.complexNilradical.toSubmodule := by
  let U := (C).complexLie ⊔ P.complexNilradical.toSubmodule
  let f := P.complexParabolicLie.incl.toLinearMap -
    P.zeroLeviRealization.complexInclusion.toLinearMap.comp P.zeroProjectionLie.toLinearMap
  refine P.complexParabolicLie_le_of_directions (U.comap f) ?_ ?_ ?_ X
  · intro Y
    let Z := (1 : ℂ) ⊗ₜ[ℝ] Y
    change (P.complexParabolicZeroLeviInclusion Z).val - P.zeroLeviRealization.complexInclusion
      (P.zeroProjectionLie (P.complexParabolicZeroLeviInclusion Z)) ∈ U
    rw [P.zeroProjectionLie_inclusion,P.zeroSection_val,sub_self]; exact U.zero_mem
  · intro H
    change (P.realParabolicSplitVector H).val - P.zeroLeviRealization.complexInclusion
      (P.zeroProjectionLie (P.realParabolicSplitVector H)) ∈ U
    erw [P.zeroProjectionLie_split,map_zero,sub_zero]
    exact Submodule.mem_sup_left ((C).ofReal (P.splitToCartan hp H)).property
  · intro Y hY
    change (P.realParabolicNilVector Y hY).val - P.zeroLeviRealization.complexInclusion
      (P.zeroProjectionLie (P.realParabolicNilVector Y hY)) ∈ U
    erw [P.zeroProjectionLie_nil,map_zero,sub_zero]
    exact Submodule.mem_sup_right (P.one_tmul_mem_complexNilradical (Y := Y) hY)

namespace CuspidalPresentation
variable {γ P} (D : CuspidalPresentation.{u,v,w} γ P)
local notation "j" => P.zeroLeviRealization.complexInclusion
local notation "V" => Module.Dual ℂ D.cartan.complexLie

include hp in
theorem local_positive_iff {β : V} (hb : D.cartan.IsRoot β) :
    D.cartan.IsParabolicRoot (γ.weight.comp D.inclusion) β ↔ 0 < γ.compactDegree (D.extendWeight β) := by
  have hpos (H : D.cartan.complexLie) (hh : D.cartan.IsCoroot β H) :
      0 < (D.cartan.compactWeight (γ.weight.comp D.inclusion) H).re ↔
        0 < γ.compactDegree (D.extendWeight β) := by
    obtain ⟨c,hc,he⟩ := γ.compactWeight_coroot (D.extendWeight_imaginary hp hb).1 (D.inclusion_coroot hp hh)
    unfold VoganCartan.compactWeight at he ⊢
    rw [LinearMap.comp_apply,D.compact_inclusion] at he
    rw [LinearMap.comp_apply,D.local_projection,LinearMap.comp_apply,he,Complex.ofReal_re,
      mul_pos_iff_of_pos_left hc]
    rfl
  constructor
  · rintro ⟨_,H,hh,hp'⟩
    exact (hpos H hh).mp hp'
  · intro he
    obtain ⟨H,hh⟩ := hb.existsUnique_coroot.exists
    exact ⟨hb,H,hh,(hpos H hh).mpr he⟩

include hp in
theorem extend_positive {β : V} (hb : D.cartan.IsParabolicRoot (γ.weight.comp D.inclusion) β) :
    D.extendWeight β ∈ γ.imaginaryPositive :=
  ⟨D.extendWeight_imaginary hp hb.1,(D.local_positive_iff hp hb.1).mp hb⟩

include hp in
theorem restrict_positive {α : W} (ha : α ∈ γ.imaginaryPositive) :
    D.cartan.IsParabolicRoot (γ.weight.comp D.inclusion) (α.comp D.inclusion) := by
  rw [D.local_positive_iff hp (D.restrict_isRoot hp ha.1),D.extendWeight_restrict ha.1]
  exact ha.2

include hp in
theorem borelNilradical_map : D.borel.ambientNilradical.map (j).toLinearMap =
    (C).rootSum γ.imaginaryPositive := by
  rw [D.geometry.2.2.2]
  apply le_antisymm
  · erw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun β => iSup_le fun hb Y hy => ?_
    exact (C).rootSpace_le_sum (D.extend_positive hp hb) (D.map_mem_rootSpace hp hy)
  apply (C).rootSum_le
  intro α ha Y hY
  obtain ⟨Z,hZ,rfl⟩ := D.lift_imaginary hp ha.1 hY
  exact ⟨Z,D.cartan.rootSpace_le_sum (S := {β | D.cartan.IsParabolicRoot (γ.weight.comp D.inclusion) β})
    (D.restrict_positive hp ha) hZ,rfl⟩

/-- Sum of the ambient real parabolic's complex nilradical and the image
of the Borel nilradical from the zero Levi. -/
def cuspidalRadical : Submodule ℂ R.complexLieAlgebra :=
  P.complexNilradical.toSubmodule ⊔ D.borel.ambientNilradical.map (j).toLinearMap

include hp in
theorem cuspidalRadical_eq : D.cuspidalRadical = (C).rootSum (γ.splitFirst P hp) := by
  rw [cuspidalRadical,γ.complexNilradical_eq P hp,D.borelNilradical_map hp,γ.splitFirst_eq P hp,
    (C).rootSum_union]

include hp in
set_option maxHeartbeats 800000 in
theorem cuspidalMap_range : LinearMap.range (P.cuspidalMap D.borel).lieHom.toLinearMap =
    (C).rootSum (insert 0 (γ.splitFirst P hp)) := by
  rw [(C).rootSum_zero_insert,← D.cuspidalRadical_eq hp]
  let U := (C).complexLie ⊔ D.cuspidalRadical
  have hi : D.borel.ambientNilradical.map (j).toLinearMap ≤ U := le_sup_of_le_right le_sup_right
  have hr : (C).complexLie ⊔ P.complexNilradical.toSubmodule ≤ U := sup_le_sup_left le_sup_left _
  apply le_antisymm
  · intro Y hy
    obtain ⟨X,rfl,hX⟩ := (P.mem_cuspidalMap_range D.borel Y).mp hy
    have he : (j) (P.zeroProjectionLie X) ∈ U := by
      obtain ⟨Z,N,hZ⟩ := D.borel.exists_levi_add_nil ⟨_,hX⟩
      have hz : D.borel.levi.complexInclusion Z ∈ D.cartan.complexLie := D.range_eq.le ⟨Z,rfl⟩
      have hk : (j) (D.borel.levi.complexInclusion Z) ∈ (C).complexLie :=
        (D.inclusion_eq ⟨_,hz⟩) ▸ (D.inclusion ⟨_,hz⟩).property
      have eq : P.zeroProjectionLie X = D.borel.levi.complexInclusion Z + N.val.val := congrArg Subtype.val hZ
      erw [eq,map_add]
      exact U.add_mem (Submodule.mem_sup_left hk) (hi ⟨_,⟨N.val,N.property,rfl⟩,rfl⟩)
    exact (U.sub_mem_iff_left he).mp (hr (γ.parabolic_sub_projection_mem P hp X))
  refine sup_le (D.cartanSource.cartan_le_range ?_) (sup_le ?_ ?_)
  · intro X
    let H : P.splitPart := ⟨(X.val : A),hp.ge (Submodule.mem_map_of_mem X.property)⟩
    apply (P.mem_cuspidalMap_range D.borel _).mpr
    refine ⟨P.realParabolicSplitVector H,rfl,?_⟩
    rw [P.zeroProjectionLie_split]; exact D.borel.lie.zero_mem
  · apply P.complexNilradical_le_of_real
    intro Y hY
    apply (P.mem_cuspidalMap_range D.borel _).mpr
    refine ⟨P.realParabolicNilVector Y hY,rfl,?_⟩
    rw [P.zeroProjectionLie_nil]; exact D.borel.lie.zero_mem
  · rintro _ ⟨_,⟨N,_,rfl⟩,rfl⟩
    exact ⟨_,P.cuspidalMap_section D.borel N⟩
end CuspidalPresentation
end VoganCharacterData
end Langlands.RealReductive
