import Langlands.Global.Factors.RelativeCertifiedPoleComparisonsReduction
import Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof
import Langlands.Automorphic.AssociatedGammaFinal
import Langlands.Automorphic.AssociatedTemperedAssembly
import Langlands.Automorphic.StableTwistGammaMatchProof
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.LocalFactor.NonabelianSystemExistsProof

/-!
# Certified local pole comparisons for witnessed relative pairs

A proof of `Langlands.Global.PoleComparison.RelativeCertifiedPoleComparisonsStatement`
(Henniart 2000, Lemme 2.8, in the finite-relative witnessed setting). Henniart's
Corollaire 2.3 at the universes of the witnessed generators is obtained from proved
Library theorems: the completed global Rankin–Selberg functional equation of cuspidal
pairs, Théorème 2.3, and the tempered assembly. The conditional theorem
`relativeCertifiedPoleComparisons_of_temperedFactor` then gives the target.
-/

set_option autoImplicit false

universe uF uW uP

namespace Langlands.Global.PoleComparison

open Langlands.ClassFieldTheory.Global

/-- **Henniart (2000), Corollaire 2.3 and Lemme 2.8, for witnessed relative pairs**: at
every finite place and every nontrivial additive character, the witnessed relative pairs
admit certified pole comparisons. -/
theorem relativeCertifiedPoleComparisons :
    RelativeCertifiedPoleComparisonsStatement.{uF, uW, uP} := by
  have hFE : CuspidalPairGlobalFunctionalEquationStatement.{uF, uF} :=
    cuspidalPairFunctionalEquationFactorization
      RankinSelbergGlobal.archimedeanFactorization
  have hGamma : RelativeWeilGroup.AssociatedGammaStatement.{uF, uW, uP, uP, 0} :=
    RelativeWeilGroup.associatedGamma_of_inputs hFE
      RelativeWeilGroup.stableTwistPairGammaMatchStatement
  have hTemp : RelativeWeilGroup.AssociatedTemperedFactorStatement.{uF, uW, uP, uP, 0} :=
    RelativeWeilGroup.associatedTemperedFactor_of_gamma_and_existence hGamma
      LocalClassField.commonClosureReciprocityExistence
      (fun _ _ K eC => LocalFactor.NonabelianSystem.exists_system K eC)
  exact relativeCertifiedPoleComparisons_of_temperedFactor hTemp

end Langlands.Global.PoleComparison
