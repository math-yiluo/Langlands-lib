import Langlands.Endoscopy.Weighted.CoverCompactProduct

/-! # Computing the compact mass from first congruence subgroups -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj NNReal

namespace Langlands.Endoscopy.Weighted
namespace CentralProjection

theorem kernelIndexRatio_of_bijOn {H G : Type*} [Group H] [Group G] (f : H →* G)
    {L : Subgroup H} {M : Subgroup G} (hb : Set.BijOn f (L : Set H) (M : Set G))
    (hm : M.index ≠ 0) :
    kernelIndexRatio f = (L.index : ℝ≥0) / (M.index : ℝ≥0) := by
  have he : L.map f = M := SetLike.coe_injective hb.image_eq
  have hker : L ⊓ f.ker = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    exact hb.injOn hx.1 L.one_mem ((MonoidHom.mem_ker.mp hx.2).trans (map_one f).symm)
  have h₁ := projected_index_factor f (show L ≤ ⊤ from le_top)
  rw [Subgroup.relIndex_top_right, inf_eq_left.mpr le_top, ← Subgroup.inf_relIndex_right L f.ker,
    hker, Subgroup.relIndex_bot_left, he, Subgroup.map_top] at h₁
  have h₂ : M.relIndex f.range * f.range.index = M.index :=
    Subgroup.relIndex_mul_index (by rw [← he]; exact Subgroup.map_le_range _ _)
  have hn : (M.relIndex f.range : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr (left_ne_zero_of_mul (h₂.symm ▸ hm))
  rw [h₁, ← h₂, Nat.cast_mul, Nat.cast_mul, mul_comm _ (M.relIndex f.range : ℝ≥0),
    mul_div_mul_left _ _ hn]
  rfl

end CentralProjection

open GroupScheme CentralProjection SimultaneousTransfer
namespace RationalLie.CoverReduction

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  (A : CoverReduction i M N) {U : Subgroup (rationalPoints G)}
  (hu : A.O.integralPoints.map (rationalPoints.map A.z) ≤ U)

attribute [local instance] actualDescentPointTop descentPointGroup

set_option maxHeartbeats 1400000

/-- The product first congruence subgroup intersected with the compact factors. -/
def firstSource (U : Subgroup (rationalPoints G)) :
    Subgroup (A.O.integralPoints.prod (U.comap (rationalPoints.map i))) :=
  (A.zmodel.data.first.toSubgroup.prod A.h.data.first.toSubgroup).subgroupOf _

theorem firstSource_bijOn :
    Set.BijOn (A.compactProduct hu) (A.firstSource U)
      (A.g.data.first.toSubgroup.subgroupOf U) := by
  let : IsAdicComplete 𝓂[F] 𝒪[F] := by
    let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  have hb := A.fibers.bijOn
  refine ⟨fun p hp => hb.mapsTo (show p.val ∈ _ from hp), ?_, ?_⟩
  · intro x hx y hy he
    exact Subtype.ext (hb.injOn (x₁ := x.val) (x₂ := y.val) hx hy (congrArg Subtype.val he))
  · intro x hx
    obtain ⟨⟨a,b⟩, ⟨ha,hb⟩, he⟩ := hb.surjOn (show x.val ∈ A.g.data.first from hx)
    have hw : a ∈ A.O.integralPoints := by
      rw [← A.zmodel.integral]
      exact A.zmodel.data.first_le ha
    have hj : rationalPoints.map i b ∈ U := by
      have hm : A.f (a,b) ∈ U := he.symm ▸ x.property
      rw [A.prod] at hm
      simpa only [inv_mul_cancel_left] using U.mul_mem (U.inv_mem (hu ⟨a,hw,rfl⟩)) hm
    exact ⟨⟨(a,b), hw, hj⟩, ⟨ha,hb⟩, Subtype.ext he⟩

theorem firstSource_index (U : Subgroup (rationalPoints G)) :
    (A.firstSource U).index =
      Nat.card (Lie.AffinePoints A.O.specialFibre 𝓀[F]) *
        N.congruenceSubgroup.relIndex (U.comap (rationalPoints.map i)) := by
  let : IsAdicComplete 𝓂[F] 𝒪[F] := by
    let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace F
    let : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup (G := F)
    infer_instance
  unfold firstSource
  rw [← Subgroup.relIndex, product_relIndex, ← A.zmodel.integral, A.zmodel.data.first_relIndex,
    A.h.first]

variable [LocallyOfFiniteType G.X.hom]

/-- Only finite residue orders and congruence indices enter this formula.
There is no containment requirement on `U` in the ambient integral subgroup. -/
theorem compactProduct_congruence (hc : IsCompact (U : Set (rationalPoints G))) :
    kernelIndexRatio (A.compactProduct hu) =
      (Nat.card (Lie.AffinePoints A.O.specialFibre 𝓀[F]) : ℝ≥0) *
        (N.congruenceSubgroup.relIndex (U.comap (rationalPoints.map i)) : ℝ≥0) /
        (M.congruenceSubgroup.relIndex U : ℝ≥0) := by
  have := Langlands.Haar.finiteIndex_subgroupOf_compact_open U A.g.data.first.toSubgroup hc
    A.g.data.first.isOpen
  rw [kernelIndexRatio_of_bijOn _ (A.firstSource_bijOn hu) Subgroup.FiniteIndex.index_ne_zero,
    A.firstSource_index, Nat.cast_mul, A.g.first]
  rfl

end RationalLie.CoverReduction
end Langlands.Endoscopy.Weighted
