import Langlands.AbelianVariety.FiniteField.RationalTateVirtualFrobenius
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDatum

/-! # Tate comparison for two virtual twists -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField Langlands.AbelianScheme Langlands.Global
open Langlands.Global.AdelicFunctoriality Langlands.GaloisRepresentation
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.AbelianScheme.Tate.PrimeAdic
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Intertwiners of the two virtual Frobenii on Tate space come from the
scalar extension of the geometric rational Hom space. -/
def VirtualTwistTateHomStatement {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}
    (X Y : VirtualTwist v r) (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  let T := Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))
  ℓ ≠ p → Langlands.AbelianVariety.linearIntertwiners (rationalEndAction T ℓ X.abelian X.frobenius)
    (rationalEndAction T ℓ Y.abelian Y.frobenius) ≤
      (extendRationalTateHomMapAt X.abelian Y.abelian ℓ T).range

end Langlands.Shimura.PEL.KottwitzPointCount
