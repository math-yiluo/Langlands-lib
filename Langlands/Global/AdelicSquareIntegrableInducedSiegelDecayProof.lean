import Langlands.Global.AdelicSiegelSetupConjugacyProof
import Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayAssembly
import Langlands.Global.AdelicSquareIntegrableInducedAmbientDecayReduction
import Langlands.Global.AdelicSquareIntegrableInducedRelativeWeakTermVanishing

/-! # Siegel-set decay of square-integrable inducing forms on the Levi -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open InfiniteAdelicGroupPoints (smoothModel)

set_option maxHeartbeats 1200000 in
/-- Derivative bounds and relative weak constant-term vanishing give ambient Siegel
chamber decay for a square-integrable inducing form. -/
theorem squareIntegrableInducedFormAmbientDecay : SquareIntegrableInducedFormAmbientDecayStatement := by
  intro F _ _ G _ _ _ hG K N d rho hsmooth hcalc hKmax hrho hN fam hK J φ hφ T₀ j hsetup
  let Kinf := K.comap (ofInfinite F G).toMonoidHom
  have hGrowth := squareIntegrableInducedFormSiegelGrowth F G K rho hsmooth hcalc hKmax fam hK J φ hφ T₀ j hsetup
  have hWeak := squareIntegrableInducedFormRelativeWeakTermVanishing F G hG K rho hsmooth hcalc hKmax hrho hN
    fam hK J φ hφ
  have hDerivative (X : smoothModel F d) : fam.HasSiegelChamberGrowth j rho (adelicDirectionalValue hsmooth X φ) := by
    simpa only [adelicIteratedDirectionalValue_cons, adelicIteratedDirectionalValue_nil] using hGrowth [X]
  have hRemainder := relativeMaximalRemainderDecay F G fam Kinf rho hsmooth hN hrho J φ hφ.1 T₀ j hsetup hDerivative
  have hForm : fam.HasSiegelChamberGrowth j rho φ := by
    simpa only [adelicIteratedDirectionalValue_nil] using hGrowth []
  exact fam.hasSiegelLogDecayAlongLevi_of_weakTermVanishing j rho hsmooth Kinf
    hsetup hN hrho J hφ.1 hφ.2.1 hWeak hForm hRemainder

/-- Every square-integrable inducing form has rapid logarithmic decay, relative to the
Siegel half modulus, uniformly on the specified norm-one Levi Siegel set and compact right factor. -/
theorem squareIntegrableInducedFormSiegelDecay : SquareIntegrableInducedFormSiegelDecayStatement :=
  squareIntegrableInducedFormSiegelDecay_of_ambientDecay siegelSetupConjugacy
    squareIntegrableInducedFormAmbientDecay

end Langlands.Global
