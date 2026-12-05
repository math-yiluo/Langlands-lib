import Langlands.AbelianScheme.NeronModelExistence
import Langlands.AbelianScheme.SemiabelianModelNeronProof
import Langlands.AbelianScheme.SemistableJacobianNeronReduction
import Langlands.AbelianScheme.SemistableJacobianSemiabelianModelProof

/-!
# Semiabelian Néron reduction of Jacobians of curves with a semistable model

The theorem `semistableJacobianNeron` proves `SemistableJacobianNeronStatement`.
-/

universe u

namespace Langlands.AbelianScheme

/-- The Jacobian of the generic fibre of a normal semistable curve over a discrete valuation
ring has a Néron model whose geometric special fibre has semiabelian identity component
(Bosch, Lütkebohmert and Raynaud, *Néron models*, §7.4, discussion after Theorem 1, and §9.7,
Corollary 2). -/
theorem semistableJacobianNeron : SemistableJacobianNeronStatement.{u} :=
  semistableJacobianNeronReduction neronModelExistence semiabelianModelNeron
    semistableJacobianSemiabelianModel

end Langlands.AbelianScheme
