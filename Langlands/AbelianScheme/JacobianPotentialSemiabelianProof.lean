import Langlands.AbelianScheme.JacobianPotentialSemiabelianReduction
import Langlands.AbelianScheme.CurveSemistableReductionProof
import Langlands.AbelianScheme.CurveAlbaneseBaseChangeProof
import Langlands.AbelianScheme.SemistableJacobianNeronProof

/-! # Potential semiabelian reduction of Jacobians

The Jacobian of a smooth proper geometrically connected curve over the fraction field of a
discrete valuation ring acquires semiabelian Néron reduction over a finite separable extension
(Bosch, Lütkebohmert and Raynaud, *Néron Models*, §7.4 and §9.7, Corollary 2). The proof
applies `jacobianPotentialSemiabelianReduction` to the semistable reduction theorem for curves,
to the compatibility of the Albanese variety of a curve with base change and to the
semiabelian Néron reduction of the Jacobian of a semistable curve. -/

universe u

namespace Langlands.AbelianScheme

/-- The Jacobian of a smooth proper geometrically connected curve over the fraction field of a
discrete valuation ring has, after a finite separable extension, Néron models with semiabelian
reduction (Bosch, Lütkebohmert and Raynaud, *Néron Models*, §7.4 and §9.7, Corollary 2). -/
theorem jacobianPotentialSemiabelian : JacobianPotentialSemiabelianStatement.{u} :=
  jacobianPotentialSemiabelianReduction curveSemistableReduction curveAlbaneseBaseChange
    semistableJacobianNeron

end Langlands.AbelianScheme
