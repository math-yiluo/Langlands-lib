import Langlands.Representation.RealReductive.HilbertRepresentationIsometry

/-! # The zero group of the Levi factor `M`

In the Langlands decomposition `P = MAN`, the projection `MA → M` extends continuous
real characters of `M` to `MA`. Consequently `⁰M = M`. Restricting continuous real
characters of `G` to `MA` also gives `M ≤ ⁰G`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- The inclusion `⁰M → M` as an isomorphism of topological groups. -/
def zeroLeviZeroGroupEquiv : P.zeroLevi.zeroGroup ≃ₜ* P.zeroLeviSubgroup where
  toFun := Subtype.val
  invFun m := ⟨m, P.zeroLevi_zeroGroup_eq_top.symm ▸ Subgroup.mem_top m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

@[simp] theorem zeroLeviZeroGroupEquiv_apply (m : P.zeroLevi.zeroGroup) :
    P.zeroLeviZeroGroupEquiv m = (m : P.zeroLeviSubgroup) :=
  rfl

/-- The Levi factor `M` is contained in the ambient zero group `⁰G`. -/
theorem zeroLeviSubgroup_le_zeroGroup : P.zeroLeviSubgroup ≤ R.zeroGroup := by
  intro m hm
  rw [R.mem_zeroGroup]
  intro χ hχ
  exact hm.2 (χ.comp P.leviSubgroup.subtype) (hχ.comp continuous_subtype_val)

end Langlands.RealReductive.ParabolicPair
