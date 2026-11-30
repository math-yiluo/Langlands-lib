import Mathlib.GroupTheory.Subgroup.Center

/-! # The commutative group structure on the center -/

namespace Langlands.Group.Center

universe u

/-- The centre of a group, with its commutative group structure. -/
abbrev centerCommGroup (N : Type u) [Group N] : CommGroup (Subgroup.center N) :=
  { (inferInstance : Group (Subgroup.center N)) with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }

end Langlands.Group.Center
