import Langlands.Geometry.LambdaAdicWeilSheafLattice
import Langlands.Geometry.LambdaAdicWeilSheafData
import Langlands.Geometry.LambdaAdicWeilSheafStalkFrobenius
import Langlands.Geometry.LambdaAdicWeilCohomologyProof

/-!
# The Weil sheaf of a lisse reduction system

This module proves `LambdaAdicWeilSheafStatement` (`lambdaAdicWeilSheaf`), the existence of the
Weil sheaf of a lisse reduction system with its Frobenius compatibilities on stalks and on
cohomology (Deligne, *La conjecture de Weil. II*, §1.1.14).

The proof applies the reduction `lambdaAdicWeilSheafReduction` of `LambdaAdicWeilSheafInputs`
to its four inputs:

- `fibreLattice` (`FibreLatticeStatement`, module `LambdaAdicWeilSheafLattice`);
- `weilSheafDataOfLattice` (`WeilSheafDataOfLatticeStatement`, module `LambdaAdicWeilSheafData`);
- `stalkFrobenius` (`StalkFrobeniusStatement`, module `LambdaAdicWeilSheafStalkFrobenius`);
- `cohomologyFrobenius` (`CohomologyFrobeniusStatement`, module
  `LambdaAdicWeilCohomologyProof`).
-/

namespace Langlands.Geometry.LambdaAdicWeilSheaf

universe u wX wY wR

/-- **Existence of the Weil sheaf of a lisse reduction system** (Deligne, Weil II, §1.1.14):
every lisse reduction system on the geometric fibre carries Weil sheaf data satisfying the
stalk compatibilities (S′) and (S) and the cohomology compatibility (C). -/
theorem lambdaAdicWeilSheaf : LambdaAdicWeilSheafStatement.{u, wX, wY, wR} :=
  lambdaAdicWeilSheafReduction fibreLattice weilSheafDataOfLattice stalkFrobenius
    cohomologyFrobenius

end Langlands.Geometry.LambdaAdicWeilSheaf
