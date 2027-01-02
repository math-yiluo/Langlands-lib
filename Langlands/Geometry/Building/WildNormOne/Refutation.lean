import Langlands.Geometry.Building.TameDescent.TameLiftedGroups

/-! # Negation of the scaled comparison in unramified lifts -/

namespace Langlands.Geometry.Building.WildNormOne

/-- The universal comparison with the intrinsic upper group at scaled
depth fails already for fields and schemes in universe zero. -/
def RefutationStatement : Prop := ¬ TameLiftedGroupsStatement.{0}

end Langlands.Geometry.Building.WildNormOne
