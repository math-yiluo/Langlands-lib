import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicLeviSiegelDecay
import Langlands.Global.AdelicWeakOrbitDecay
import Langlands.Global.AdelicWeakConstantTermEigenReduction
import Langlands.Global.AdelicParameterTwistAutomorphyReduction
import Langlands.Global.AdelicParameterTwistCenterFiniteReduction
import Langlands.Global.AdelicNormalizedExponentDecompositionReduction
import Langlands.Global.AdelicLogSquareIntegrableSiegelDerivativeReduction
import Langlands.Global.AdelicLocalL2DerivativeBoundProof
import Langlands.Automorphic.GroupSchemeHarishChandraParabolicReduction

/-! # Reduction of weak constant-term vanishing to counting and Harish-Chandra theory -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open GroupScheme AdelicGroupPoints AdelicSiegelFactors Automorphic.GroupSchemeFunctions

private theorem adelicStandardConstantTermAutomorphy :
    AdelicStandardConstantTermAutomorphyStatement := by
  intro F _ _ G _ _ _ _ K N d rho hsmooth _ hrho fam _ Q P hQP f hf
  exact constantTermAutomorphy F G fam (K.comap (ofInfinite F G).toMonoidHom) rho hsmooth hrho
    P Q hQP f hf

private theorem eigenvectorIntegrability_of_siegelDecay
    (hDec : AdelicAutomorphicExponentDecompositionStatement)
    (hSiegel : LogSquareIntegrableSiegelDerivativeBoundsStatement)
    (hTwist : ParameterTwistCenterFiniteStatement.{0}) :
    LogSquareIntegrableWeakConstantTermEigenvectorIntegrabilityStatement := by
  intro F _ _ G _ _ _ hG K N d rho hsmooth hcalc hKmax hrho fam hIwa f hf J ψ hψ hLower
  dsimp only
  let : IsClosedImmersion (fam.p J).hom.hom.left := (fam.isCompatible J).parabolic.isClosedSubgroup
  let hJ := fam.isIwasawaCompact_of_bot hIwa J
  intro lam w hunit hw _ hEig
  have hWAut := fam.isAutomorphicOn_of_mem_splitComponentOrbitSpan J hψ.isAutomorphicOn hw
  obtain ⟨hleft, hsm, hfin, hcen, hgrowth⟩ := hWAut
  have hTwistAut :
      IsAutomorphicFunctionOn F G hsmooth hcalc (parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J))
        (K.comap (ofInfinite F G).toMonoidHom) rho (hJ.parameterTwist w (-lam)) :=
    ⟨hJ.isLeftInvariantUnder_parameterTwist (fam.iU J) (fam.l J)
        (fam.isUnipotentRadical J).1.isUnipotent hleft (-lam),
      hJ.isAdelicSmoothFunction_parameterTwist hKmax hsmooth hsm (-lam),
      hJ.isInfiniteSubgroupFiniteFunction_parameterTwist hfin (-lam),
      hTwist F G fam J K hJ hKmax hsmooth hcalc w
        (fun x hx g => hleft x (Subgroup.mem_sup_left hx) g) hsm hcen (-lam),
      hJ.hasModerateGrowthFunction_parameterTwist rho hrho hgrowth (-lam)⟩
  apply fam.isSquareIntegrableInducedForm_parameterTwist_of_eigenvector J hJ.isCompact rho hsmooth hcalc
    hJ hEig hTwistAut
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · let : Subsingleton (AdelicGroupPoints F G) := subsingleton_adelicGroupPoints_of_closed_zeroMatrix rho hrho
    let : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F (fam.M J)) :=
      isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F (fam.M J)
        (fam.isCompatible J).levi.isConnectedReductive
    have hconst : (fam.normOneLeviSquare J w :
        K × NormOneRationalQuotient F (fam.M J) → ℝ) = fun _ => ‖w 1‖ ^ 2 := by
      funext x
      unfold StandardParabolicFamily.normOneLeviSquare
      rw [Subsingleton.elim (_ * x.1.val) 1]
    rw [hconst]
    exact integrable_const _
  obtain ⟨T₀, j, hsetup⟩ := exists_siegelAlgebraicSetup_of_generic F fam.i fam.ν
    fam.connectedReductive fam.maximalSplit fam.generic
  have hDecay : fam.HasSiegelLogDecayAlongLevi j rho J w :=
    fam.exists_siegelLogDecay_weakOrbit j rho hsmooth adelicStandardConstantTermAutomorphy hDec
      hSiegel hsetup hN hrho hKmax hIwa hf J hψ hLower hw hunit hEig
  exact fam.integrable_normOneLeviSquare_of_siegelLogDecay j rho J hsetup hN hrho hJ.isCompact
    hsm.1 hleft hDecay hunit hEig

/-- The exact Delorme vanishing implication follows from the three analytic inputs
in the displayed statement. The finite parabolic induction is performed by the
weak constant-term eigenvector reduction. -/
theorem temperedWeakConstantTermVanishing_of_siegelDecay
    (hDec : AdelicAutomorphicExponentDecompositionStatement)
    (hSiegel : LogSquareIntegrableSiegelDerivativeBoundsStatement)
    (hTwist : ParameterTwistCenterFiniteStatement.{0}) :
    TemperedWeakConstantTermVanishingStatement :=
  temperedWeakConstantTermVanishing_of_eigenvectorIntegrability
    (logSquareIntegrableWeakConstantTermExistence_of_automorphy adelicStandardConstantTermAutomorphy hDec)
    (eigenvectorIntegrability_of_siegelDecay hDec hSiegel hTwist)

/-- Arithmetic Harish-Chandra finiteness, the finite transfer of enveloping centers, and
the sharp Siegel count suffice for Delorme's weak constant-term vanishing implication. -/
def AdelicTemperedWeakVanishingReductionStatement : Prop :=
  ArithmeticHarishChandraFinitenessStatement.{0} →
  ParabolicLeviCenterRestrictionStatement.{0} →
  SiegelRationalConjugateCountingStatement →
  TemperedWeakConstantTermVanishingStatement

theorem adelicTemperedWeakVanishingReduction : AdelicTemperedWeakVanishingReductionStatement := by
  intro hArithmetic hCenter hCount
  exact temperedWeakConstantTermVanishing_of_siegelDecay
    (adelicNormalizedExponentDecompositionReduction
      (parabolicHarishChandraFiniteness_of_arithmetic_and_center hArithmetic hCenter))
    (logSquareIntegrableSiegelDerivativeBounds_of_reduction adelicLocalL2DerivativeBound hCount)
    (parameterTwistCenterFiniteReduction hCenter)

end Langlands.Global
