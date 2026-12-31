import Langlands.Representation.CuspidalInduction.ShiftProducts
import Langlands.Representation.CuspidalInduction.ZeroSupport

/-! Transport both opposite factors and the normalizer of the switch
through the same group element. -/
namespace CuspidalInduction
variable {G : Type*} [Group G] {g m : G} {U Q A B : Subgroup G}

theorem MovesGroup.switch (u : MovesGroup g U A) (q : MovesGroup g Q B)
    (s : Switch U Q m) : Switch A B (g*m*g⁻¹) := by
  obtain ⟨v,hv,n,w,hw,eq,mov⟩ := s
  have a : MovesGroup n U Q := mov
  refine ⟨_,(q _).mp hv,g*n*g⁻¹,_,(q _).mp hw,?_,(q.mul a).mul u.inv⟩
  rw [← eq]
  group

theorem MovesGroup.switch_back (u : MovesGroup g U A) (q : MovesGroup g Q B)
    (s : Switch U Q (g⁻¹*m*g)) : Switch A B m := by
  have e := u.switch q s
  rwa [show g*(g⁻¹*m*g)*g⁻¹ = m by group] at e

end CuspidalInduction
