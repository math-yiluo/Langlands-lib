import Langlands.AbelianScheme.NeronOggShafarevichReduction
import Langlands.AbelianScheme.NeronModelExistenceReduction
import Langlands.AbelianScheme.WeakNeronModelExistenceReduction
import Langlands.AbelianScheme.NeronModelOfWeakNeronModelProof
import Langlands.AbelianScheme.StrictHenselianRationalTorsionGoodReductionProof
import Langlands.AlgebraicGeometry.DvrSmootheningProof
import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionProof

/-! # Proof of the Néron–Ogg–Shafarevich criterion for good reduction -/

universe u

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry

/-- The Néron–Ogg–Shafarevich criterion: an abelian variety over the fraction field of a
discrete valuation ring whose rational `ℓ`-adic Tate module is unramified, for a prime `ℓ`
invertible in the ring, is the generic fibre of an abelian scheme over the ring. The proof
supplies the existence of Néron models and the good reduction criterion from rational
prime-power torsion over a strictly Henselian unramified extension to
`neronOggShafarevichReduction`. -/
theorem neronOggShafarevich : NeronOggShafarevichStatement.{u} :=
  neronOggShafarevichReduction
    (neronModelExistenceReduction (weakNeronModelExistenceReduction dvrSmootheningStatement)
      birationalGroupLawSolution neronModelOfWeakNeronModel)
    strictHenselianRationalTorsionGoodReduction

end Langlands.AbelianScheme
