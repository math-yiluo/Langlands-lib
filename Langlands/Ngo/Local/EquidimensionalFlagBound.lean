import Langlands.Ngo.Local.EquidimensionalFixedFlags

/-! # The fixed flag bound from equidimensionality -/

universe u
namespace Langlands.Ngo.Local

/-- Equidimensional charts imply the expected upper bound on fields of
 definition for arbitrary fixed affine flags. -/
def EquidimensionalFlagBoundStatement : Prop :=
  EquidimensionalFixedFlagsStatement.{u} → FixedFlagBoundStatement.{u}

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.EquidimensionalFlagBoundStatement
#print Langlands.Ngo.Local.EquidimensionalFlagBoundStatement
