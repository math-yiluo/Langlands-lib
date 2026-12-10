import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice
import Langlands.Representation.RealReductive.RankOneParabolicCompact
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-! # The full Levi for the central split Lie part -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- In inner type, a parabolic whose split Lie part is the split center has full Levi. -/
theorem leviSubgroup_eq_top_of_splitLiePart_eq (hR : R.IsInnerType)
    (hP : P.splitLiePart.toSubmodule = R.lieSplitComponent) : P.leviSubgroup = ⊤ := by
  apply top_unique
  intro g _
  apply P.mem_leviSubgroup.mpr
  intro H hH
  let X : R.lieAlgebra := ⟨H, P.splitPart_le hH⟩
  have hX : X ∈ R.lieSplitComponent := hP ▸ P.mem_splitLiePart.mpr hH
  have h := congrArg Subtype.val (R.adjoint_eq_self_of_mem_lieSplitComponent hR g hX)
  simpa only [RealReductiveGroup.coe_adjoint_apply, RealReductiveGroup.ad_apply] using h

/-- The inclusion of the full Levi as a topological group isomorphism. -/
def fullLeviEquiv (hP : P.leviSubgroup = ⊤) : P.leviSubgroup ≃ₜ* G where
  toFun := Subtype.val
  invFun g := ⟨g, hP.symm ▸ Subgroup.mem_top g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- For the full Levi, the zero Levi is the ambient zero group. -/
theorem zeroLeviSubgroup_eq_zeroGroup_of_leviSubgroup_eq_top
    (hP : P.leviSubgroup = ⊤) : P.zeroLeviSubgroup = R.zeroGroup := by
  refine le_antisymm P.zeroLeviSubgroup_le_zeroGroup fun g hg => ?_
  let e := (P.fullLeviEquiv hP).symm
  refine ⟨(e g).property, fun χ hχ => ?_⟩
  exact R.mem_zeroGroup.mp hg (χ.comp e.toMonoidHom) (hχ.comp e.continuous)

/-- Identification of the ambient zero group with the zero Levi of a full Levi. -/
def fullLeviZeroGroupEquiv (hP : P.leviSubgroup = ⊤) : R.zeroGroup ≃ₜ* P.zeroLeviSubgroup where
  toFun g := ⟨g, (P.zeroLeviSubgroup_eq_zeroGroup_of_leviSubgroup_eq_top hP).symm ▸ g.property⟩
  invFun m := ⟨m, P.zeroLeviSubgroup_le_zeroGroup m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

end Langlands.RealReductive.ParabolicPair
