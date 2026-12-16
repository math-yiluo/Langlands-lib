import Langlands.Ngo.Support.PolarizedSpecialization

/-! # Specialization and the invariant orthogonal complement -/

namespace Langlands.Ngo.Support

universe u v w x y

/-- Every section induces an injection into the generic space whose range
has its invariant right orthogonal as a complement. -/
theorem polarizedSpecialization : PolarizedSpecializationStatement.{u,v,w,x,y} := by
  intro F _ G _ P _ _ A _ _ B _ _ _ q s a b ρ ha hb hpull hact hfix β hβ
  let i := s.comp β
  have hsec (x : A) : q (β x) = x := DFunLike.congr_fun hβ x
  have hiso (x y : A) : b (i x) (i y) = a x y := by
    change b (s (β x)) (s (β y)) = _
    rw [hpull, hsec, hsec]
  refine ⟨?_, LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hb.isRefl ?_, ?_⟩
  · intro x y hxy
    apply sub_eq_zero.mp
    apply ha.1
    intro z
    change i x = i y at hxy
    rw [← hiso, map_sub, hxy, sub_self, map_zero, LinearMap.zero_apply]
  · constructor
    · rintro ⟨_, x, rfl⟩ hx
      have hx0 : x = 0 := ha.1 x fun y => (hiso x y).symm.trans (hx ⟨i y, y, rfl⟩)
      exact Subtype.ext (show i x = 0 by rw [hx0, map_zero])
    · rintro ⟨_, y, rfl⟩ hy
      have hy0 : y = 0 := ha.2 y fun x => (hiso x y).symm.trans (hy ⟨i x, x, rfl⟩)
      exact Subtype.ext (show i y = 0 by rw [hy0, map_zero])
  · intro g x hx
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    rintro _ ⟨y, rfl⟩
    have he := hact g (s (β y)) x
    rw [hfix] at he
    exact he.trans (hx (i y) ⟨y, rfl⟩)

end Langlands.Ngo.Support
