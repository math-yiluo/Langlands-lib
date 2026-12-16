import Langlands.Shimura.Unitary.HarrisClozelRegularSphericalMatchingStatement
import Langlands.Shimura.Unitary.HarrisClozelChartFibreMatching

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory MeasureTheory.Measure Langlands.GroupScheme
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.BaseChange Langlands.QuotientIntegration
open scoped TensorProduct CategoryTheory.MonObj ENNReal

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma
open CentralSimpleUnitaryData (unitaryLevel)
attribute [local instance high] IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion

section

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [DivisionRing A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [FiniteDimensional K A] [Algebra.IsCentral K A]
  [Algebra E (Adeles K)] [IsScalarTower E K (Adeles K)] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

local notation "P" => rationalPrimePlace p
local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "Gv" => PlaceGroupPoints ℚ GQ (.inr P)
local notation "U" => UnitaryPoints p D
local notation "H" => LinearPoints K n p

variable (mG : Measure (PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr (rationalPrimePlace p))))
  (mU : Measure (UnitaryPoints p D)) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
  [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]

/-- Stable matching at regular points gives matching on every regular rational norm
fibre after pullback to the division group. -/
theorem isMatchingAt_of_unitaryRegularStableMatching
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1)
    {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)}
    (hf : UnitaryRegularStableMatching c f φ) :
    IsMatchingAt D (.inr P) mG mU (sphericalDivisionFunction D p c φ) (complexHeckeFunction f) := by
  let e := divisionRationalChartContinuousEquiv D c
  have hH : (Measure.map e mG).IsHaarMeasure := e.isHaarMeasure_map mG
  have hHr : (Measure.map e mG).IsMulRightInvariant := isMulRightInvariant_map e mG
  have hvol : Measure.map e mG (linearLevel K n p : Set H) = 1 := by
    rw [Measure.map_apply (show Measurable ⇑e from e.continuous.measurable)
        (linearLevel_isOpen K n p).measurableSet,
      show (⇑e) ⁻¹' (linearLevel K n p : Set H) = (divisionRationalChartLevel D c : Set Gv)
        from Set.ext fun y => (mem_divisionRationalChartLevel_iff_linearLevel D c y).symm]
    exact hG
  have ht := continuous_divisionRationalLocalTwist D (.inr P)
  have he : ∀ y, e (divisionRationalLocalTwist D (.inr P) y) = chartTwist c (e y) :=
    divisionRationalChartContinuousEquiv_twist D c
  intro a ha hr y₀ hy₀ rD rU gU hgU
  apply (isPlaceStableFibreMatching_iff D ha hr (.inr P) hy₀ rD rU gU hgU mG mU _ _).mpr
  have heq : e (divisionRationalLocalPoint D (.inr P) a) =
      chartUnit c (chartDiagonalUnitaryPoint D p ha) := by
    apply Units.ext
    change chartEquiv c.charts (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
      (placeCompletion ℚ (.inr P)) (divisionRationalLocalPoint D (.inr P) a) :
        placeCompletion ℚ (.inr P) ⊗[ℚ] A) =
      chartEquiv c.charts (unitaryUnit p D (chartDiagonalUnitaryPoint D p ha)).val
    rw [affinePointsEquiv_divisionRationalLocalPoint, unitaryUnit_chartDiagonalUnitaryPoint]
    rfl
  have hreg := isUnitaryRegular_chartDiagonalUnitaryPoint D p ha c hr
  have horb := isChartOrbitalMatch_of_regular c hreg hf (Measure.map e mG) mU hvol hU
  have hm : MatchesOnFibre (chartTwist c) (chartUnit c)
      (chartUnit c (chartDiagonalUnitaryPoint D p ha)) (Measure.map e mG) mU
      (complexHeckeFunction φ) (complexHeckeFunction f) := by
    intro hθ hp hC hj hrange hjθ y hy sD sU g hg
    exact isStableFibreMatching_of_chart c hreg hθ hp hC hj hrange hjθ hy
      (continuous_chartTwist c) sD sU g hg horb
  exact MatchesOnFibre.pullback ht e he heq (divisionRationalChartContinuousEquiv_inclusion D c) hm
    (divisionRationalLocalTwist_twist D (.inr P))
    (divisionRationalLocalTwist_localPoint D ha (.inr P))
    (commute_of_commute_divisionRationalLocalPoint D hr (.inr P))
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inr P))
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D (.inr P))
    (divisionRationalLocalTwist_unitaryDivisionInclusion D (.inr P)) hy₀ rD rU gU hgU

/-- The regular spherical fundamental lemma gives matching for every linear Hecke test. -/
theorem isMatchingAt_spherical_of_regular (hFL : UnitaryRegularSphericalFundamentalLemma)
    (hunr : IsUnramifiedAt P K) (B : UnitarySphericalBaseChange c)
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) :
    IsMatchingAt D (.inr P) mG mU (sphericalDivisionFunction D p c φ)
      (complexHeckeFunction (B.hom φ)) :=
  isMatchingAt_of_unitaryRegularStableMatching D p c mG mU hG hU
    (hFL E K A n D p c hunr B φ)

end

/-- Both forms of the regular comparison for the local tests. -/
theorem regularSphericalMatching : RegularSphericalMatchingStatement :=
  ⟨@isMatchingAt_of_unitaryRegularStableMatching, @isMatchingAt_spherical_of_regular⟩

end Langlands.Shimura.HarrisClozel
