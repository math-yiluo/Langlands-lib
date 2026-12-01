import Langlands.AbelianScheme.NeronModelExistenceReduction
import Langlands.AbelianScheme.WeakNeronModelExistenceReduction
import Langlands.AlgebraicGeometry.DvrSmootheningProof
import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionProof
import Langlands.AbelianScheme.NeronModelOfWeakNeronModelProof

/-!
# Existence of Néron models of abelian varieties over a DVR

The theorem `neronModelExistence` proves `NeronModelExistenceStatement`: every
abelian variety over the fraction field of a discrete valuation ring has a
commutative Néron model.
-/

universe u

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry

/-- Every abelian variety over the fraction field of a discrete valuation ring
admits a commutative Néron model (Bosch–Lütkebohmert–Raynaud, *Néron Models*,
§1.3 Corollary 2). -/
theorem neronModelExistence : NeronModelExistenceStatement.{u} :=
  neronModelExistenceReduction
    (weakNeronModelExistenceReduction dvrSmootheningStatement) birationalGroupLawSolution
    neronModelOfWeakNeronModel

end Langlands.AbelianScheme
