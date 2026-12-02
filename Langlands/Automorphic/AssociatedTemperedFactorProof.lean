import Langlands.Automorphic.AssociatedGammaFinal
import Langlands.Automorphic.AssociatedTemperedAssembly
import Langlands.Automorphic.StableTwistGammaMatchProof
import Langlands.Global.Factors.CuspidalPairPoleFactorizationReduction
import Langlands.Global.RankinSelberg.ArchimedeanFactorizationProof
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.LocalFactor.NonabelianSystemExistsProof

/-!
# Henniart's Corollaire 2.3: proof

A proof of
`Langlands.ClassFieldTheory.Global.RelativeWeilGroup.AssociatedTemperedFactorStatement`
(Henniart 2000, Corollaire 2.3; Henniart 1986, Proposition 4.5 and its Corollary) at all
five universe levels. The gamma comparison of Théorème 2.3 is obtained from the completed
global Rankin–Selberg functional equation of cuspidal pairs and the stable local comparison
under highly ramified twists; the conditional assembly
`associatedTemperedFactor_of_gamma_and_existence` then gives the L, dual L and epsilon
equalities from temperedness and local unitarity.
-/

noncomputable section

set_option autoImplicit false

universe u uV uP uQ uE

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global

/-- **Henniart (2000), Corollaire 2.3.** For relative Weil representations `S`, `S'` weakly
associated with actual cuspidal classes, at a finite place where both automorphic local
factors are irreducible, admissible and tempered and both Weil-side local components are
unitary, the pair L-factors, the dual pair L-factors and the pair epsilon factors of the
two sides agree. -/
theorem associatedTemperedFactor :
    AssociatedTemperedFactorStatement.{u, uV, uP, uQ, uE} := by
  -- the completed global Rankin–Selberg functional equation of cuspidal pairs
  have hFE : CuspidalPairGlobalFunctionalEquationStatement.{u, u} :=
    cuspidalPairFunctionalEquationFactorization
      RankinSelbergGlobal.archimedeanFactorization
  -- Henniart (2000), Théorème 2.3: the pair gamma comparison
  have hGamma : AssociatedGammaStatement.{u, uV, uP, uQ, uE} :=
    associatedGamma_of_inputs hFE stableTwistPairGammaMatchStatement
  -- Henniart (1986), Lemma 4.4 and Proposition 4.5: separation of L and epsilon factors
  exact associatedTemperedFactor_of_gamma_and_existence hGamma
    LocalClassField.commonClosureReciprocityExistence
    (fun _ _ K eC => LocalFactor.NonabelianSystem.exists_system K eC)

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
