import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.SubgroupFunctor.ClosedZariskiDescent
import Langlands.Shimura.Unitary.RationalGroupScheme

/-! # The rational centralizer of the first Kottwitz triple entry -/

noncomputable section

open NumberField Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.toSecondKindInvolution.rationalInvolution
local notation "G" => D.rationalGroupScheme

/-- Regard a rational similitude as a section of the actual rational group scheme. -/
def rationalSchemePoint (gamma₀ : (σ).similitudes) : rationalPoints G :=
  (rationalCoeffEquiv ℚ G).symm
    ((D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)).symm ((σ).diagonalPoints ℚ gamma₀))

/-- The closed rational group scheme `I₀ = G_{γ₀}` with its inclusion in `G`. -/
def rationalCentralizer (gamma₀ : (σ).similitudes) :
    SubgroupFunctor.ClosedRepresentative ((G).pointCentralizer (rationalSchemePoint D gamma₀)) :=
  SubgroupFunctor.ClosedRepresentative.ofIsClosedRepresentable
    ((G).pointCentralizer_isClosedRepresentable (rationalSchemePoint D gamma₀))

end Langlands.Shimura.PEL.KottwitzPointCount
