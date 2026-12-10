import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismStatement

/-!
# The Harish-Chandra isomorphism from Chevalley restriction
-/

universe v

namespace Langlands.Algebra.HarishChandra

/-- Homogeneous Chevalley restriction over the complex numbers gives the
Harish-Chandra isomorphism with its Verma congruence. -/
def HarishChandraIsomorphismReductionStatement : Prop :=
  ChevalleyRestrictionStatement.{0, v} → HarishChandraIsomorphismStatement.{v}

end Langlands.Algebra.HarishChandra
