import Langlands.Endoscopy.Weighted.OuterFiberReduction
import Langlands.Endoscopy.Weighted.OuterQuotientProof
import Langlands.Endoscopy.Weighted.ParabolicFiberProof

/-! # Proof of the outer descent for a moving orbital integral -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m e u v d y w z

/-- The outer descent: `OuterFiberStatement`, from the parabolic descent
`parabolicFiber` and the finite outer sum `outerQuotient`. -/
theorem outerFiberStatement : OuterFiberStatement.{t,m,e,u,v,d,y,w,z} :=
  outerFiber_of_parabolicFiber_of_outerQuotient parabolicFiber outerQuotient

end Langlands.Endoscopy.Weighted.Unramified
