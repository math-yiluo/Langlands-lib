import Langlands.Covering.BrylinskiDeligne.SplitK2CoverSymplectic
import Langlands.LinearAlgebra.TypeCInvariantQuadraticForm

/-! # Proof of `TypeCQuadraticFormStatement`

`typeCQuadraticForm` proves `TypeCQuadraticFormStatement`: for a reduced root datum whose coroots
span the cocharacter lattice and whose Cartan matrix on a base is `C_{r+1}`, every integer is the
value at the coroot of the long simple root of exactly one integral quadratic form invariant under
all coreflections, and every such form takes the value `m` at the coroot of each root whose
pairings are all even and `2 m` at the coroot of each root with an odd pairing. The proof applies
the theorem `Langlands.LinearAlgebra.TypeCInvariantQuadraticForm.classification`, whose conclusion
is the body of the statement.
-/

universe u

namespace Langlands.Covering.BrylinskiDeligne

/-- **Weyl-invariant quadratic forms in type `C_{r+1}`** (Gan–Gao, Astérisque 398 (2018),
§16.1.2 and §16.3). -/
theorem typeCQuadraticForm : TypeCQuadraticFormStatement.{u} :=
  fun _ _ _ _ _ _ P _ b _ e hP hC =>
    Langlands.LinearAlgebra.TypeCInvariantQuadraticForm.classification P b e hC hP

end Langlands.Covering.BrylinskiDeligne
