import Langlands.Global.AdeleGaloisAction
import Langlands.Global.Arithmetic.QuadraticHeckeRealScalarWeight
import Langlands.Shimura.Unitary.ClozelCMScalarRationalComparison
import Langlands.Shimura.Unitary.ClozelTensorCentralCharacter

/-! # The integral infinity type of the twisted CM scalar character -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.GroupScheme Langlands.Global AdelicFunctoriality RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ}
  {hG : IsConnectedReductive D.rationalGroupScheme}
  {hU : IsConnectedReductive D.rationalUnitaryGroupScheme}
  {T₀ : Subrepresentation (canonicalL2RightAction ℚ D.rationalUnitaryGroupScheme
    centralSplitTorusCharacter.{0} hU)}

variable (Q : D.ClozelSimilitudeTensorRealization C hG hU T₀)
  (L : Type) [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
  [Algebra L F]

set_option maxHeartbeats 1300000 in
/-- The real scalar restriction of the CM character has the selected power weight. -/
theorem ClozelSimilitudeTensorRealization.cmCentralCharacter_atInfinity_realScalar (t : ℝˣ) :
    (Q.cmCentralCharacter L).atInfinity
      (Units.map (PositiveRealIdeles.infiniteRealEmbedding L).toMonoidHom t) =
        RationalIdeleSign.complexOfRealUnit t ^ Q.exponent := by
  let a := RationalIdeleSign.realInclusion t
  let b := ideleInclusion (K := ℚ) (L := L) a
  have hb : b = infiniteIdelesInclusion L
      (Units.map (PositiveRealIdeles.infiniteRealEmbedding L).toMonoidHom t) := by
    apply Units.ext
    apply Prod.ext
    · exact AdeleGalois.infiniteAdeleMap_infiniteRealEmbedding (F := ℚ) (L := L) (t : ℝ)
    · exact map_one (finiteAdeleInclusion (K := ℚ) (L := L))
  let z := D.clozelCMScalarCentreMap L b
  have hscalar := Q.twistedCentralCharacter_rationalScalar z (clozelScalarAdelicEquiv.symm a)
    (D.clozelCMScalarIdeles_ideleInclusion L a)
  change Q.twistedCentralCharacter z = Q.character.onIdeles
    (clozelScalarAdelicEquiv (clozelScalarAdelicEquiv.symm a)) at hscalar
  rw [ContinuousMulEquiv.apply_symm_apply] at hscalar
  calc
    _ = (Q.cmCentralCharacter L).onIdeles b :=
      congrArg (Q.cmCentralCharacter L).onIdeles hb.symm
    _ = Q.character.onIdeles a := (Q.cmCentralCharacter_onIdeles L b).trans hscalar
    _ = _ := Q.character_infinity t

set_option maxHeartbeats 850000 in
/-- The CM scalar Hecke character of the norm-twisted factor is algebraic. -/
theorem ClozelSimilitudeTensorRealization.isAlgebraic_cmCentralCharacter :
    Harris.IsAlgebraic (Q.cmCentralCharacter L) :=
  Harris.isAlgebraic_of_quadratic_realScalarWeight (Q.cmCentralCharacter L) Q.exponent
    (Q.cmCentralCharacter_atInfinity_realScalar L)

/-- An integral infinity type for the twisted CM scalar character. -/
def ClozelSimilitudeTensorRealization.cmCentralInfinityType : InfinityType L :=
  Classical.choose (Q.isAlgebraic_cmCentralCharacter L)

theorem ClozelSimilitudeTensorRealization.cmCentralInfinityType_spec :
    (Q.cmCentralCharacter L).atInfinity = InfinityType.toCharacter (Q.cmCentralInfinityType L) :=
  Classical.choose_spec (Q.isAlgebraic_cmCentralCharacter L)

end Langlands.Shimura.CentralSimpleUnitaryData
