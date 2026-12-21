import Langlands.Endoscopy.MW.RealFamily

/-! # Existence of real K-spaces -/

namespace Langlands.Endoscopy.MW

/-- The projected cohomology is finite. Every real component occurs in a K-group,
and every connected reductive group with a chosen real twisting automorphism
occurs with that automorphism in a K-space. -/
def RealKExistenceStatement : Prop :=
  RealImageFiniteStatement ∧ RealComponentExistenceStatement ∧
    OrdinaryFamilyExistenceStatement ∧ KSpaceExistenceStatement

end Langlands.Endoscopy.MW
