import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Langlands.Representation.RealReductive.LeviInnerType
import Langlands.Representation.RealReductive.RankOneParabolicCompact
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Split rank of a Levi centralizer -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "L" => P.leviGroup

/-- The ambient central split Lie algebra includes into the central split Lie algebra
of a Levi centralizer. -/
def lieSplitComponentToLevi : R.lieSplitComponent →ₗ[ℝ] (L).lieSplitComponent := by
  have hLift (X : R.lieSplitComponent) : ((X : R.lieAlgebra) : 𝔸) ∈ (L).lieAlgebra :=
    P.mem_lieAlgebra_leviGroup.mpr ⟨X.val.property, fun H hH =>
      (R.commute_of_mem_lieSplitComponent X.2 ⟨H, P.splitPart_le hH⟩).symm⟩
  exact {
    toFun := fun X => ⟨⟨X, hLift X⟩,
      P.mem_leviGroup_lieSplitComponent.mpr (P.lieSplitComponent_le_splitLiePart X.2)⟩
    map_add' := fun _ _ => Subtype.ext (Subtype.ext rfl)
    map_smul' := fun _ _ => Subtype.ext (Subtype.ext rfl) }

theorem lieSplitComponentToLevi_injective : Function.Injective P.lieSplitComponentToLevi :=
  fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun Z : (L).lieSplitComponent =>
    ((Z : (L).lieAlgebra) : 𝔸)) h))

/-- The split rank bound at one passes to a Levi centralizer. -/
theorem leviGroup_hasSplitRankAtMostOne (hR : R.HasSplitRankAtMostOne) :
    (L).HasSplitRankAtMostOne := by
  intro 𝔟 _ h𝔟
  let j := P.leviLieInclusion
  let b := 𝔟.map j
  have hD (X : (L).lieAlgebra) : (L).daggerLie X ∈ 𝔟 ↔ (L).lieCartan X ∈ 𝔟 := by
    change (L).daggerLie X ∈ 𝔟.toSubmodule ↔ -(L).daggerLie X ∈ 𝔟.toSubmodule
    exact ⟨𝔟.toSubmodule.neg_mem, fun h => by simpa only [neg_neg] using 𝔟.toSubmodule.neg_mem h⟩
  obtain ⟨𝔱, h𝔱, hb⟩ := RealReductiveGroup.exists_thetaStableCartan_of_abelian_of_dagger_stable
    (a := b) (by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      change ⁅j X, j Y⁆ = 0
      rw [← j.map_lie]
      have h := (L).commute_of_mem_thetaStableCartan h𝔟 hX hY
      rw [show ⁅X, Y⁆ = 0 from Subtype.ext (sub_eq_zero.mpr h.eq), map_zero])
    (by
      rintro _ ⟨X, hX, rfl⟩
      refine ⟨(L).daggerLie X, (hD X).mpr ?_, Subtype.ext rfl⟩
      change (L).lieCartan X ∈ 𝔟.toSubmodule
      rw [← h𝔟.2]
      exact Submodule.mem_map_of_mem hX)
  let f : ↥(𝔟.toSubmodule ⊓ (L).pSpace) →ₗ[ℝ] ↥(𝔱.toSubmodule ⊓ R.pSpace) :=
    (j.toLinearMap.comp (𝔟.toSubmodule ⊓ (L).pSpace).subtype).codRestrict _
      (fun X => ⟨hb ⟨X, X.2.1, rfl⟩, X.2.2⟩)
  have hf : Function.Injective f := fun X Y h =>
    Subtype.ext (Subtype.ext (congrArg (fun Z : ↥(𝔱.toSubmodule ⊓ R.pSpace) =>
      ((Z : R.lieAlgebra) : 𝔸)) h))
  have h₁ := LinearMap.finrank_le_finrank_of_injective hf
  have h₂ := LinearMap.finrank_le_finrank_of_injective P.lieSplitComponentToLevi_injective
  have h₃ := hR 𝔱 h𝔱.1 h𝔱
  unfold RealReductiveGroup.splitRank at h₃ ⊢
  omega

end Langlands.RealReductive.ParabolicPair
