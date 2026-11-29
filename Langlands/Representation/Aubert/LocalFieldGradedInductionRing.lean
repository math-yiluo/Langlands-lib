import Langlands.Representation.Aubert.LocalFieldBinaryProductExactLengthProof
import Langlands.Representation.Aubert.LocalFieldGradedAssociativeUnitProof
import Langlands.Representation.Aubert.LocalFieldGradedCommutativityProof

/-! The actual commutative graded induction ring over a local field. -/

noncomputable section

namespace Langlands.Aubert.LocalFieldGraded

universe uF uV

variable {K : AllFieldBZ.LocalFieldPackage.{uF}} (T : K.TopologicalData)

/-- The exact GL Grothendieck ring, with normalized induction as the product
and the actual trivial rank-zero line as unit. -/
@[instance_reducible]
def inductionRing : CommRing (GradedGrothendieckGroup.{uF, uV} T) := by
  let h := localFieldBinaryProductExactLength.{uF, uV}
  let m := multiplication T h
  have laws := localFieldGradedAssociativeUnit K T h
  exact
    { toAddCommGroup := inferInstance
      mul := fun x y => m x y
      one := unit T
      mul_assoc := laws.1
      mul_comm := localFieldGradedCommutativity K T h
      one_mul := laws.2.1
      mul_one := laws.2.2
      left_distrib := fun x y z => (m x).map_add y z
      right_distrib := fun x y z => m.map_add₂ x y z
      zero_mul := fun x => m.map_zero₂ x
      mul_zero := fun x => (m x).map_zero }

end Langlands.Aubert.LocalFieldGraded
