import Langlands.Shimura.Unitary.HarrisClozelDiagonalChartMatching
import Langlands.Shimura.Unitary.HarrisClozelChartPullback
import Langlands.Shimura.Unitary.HarrisClozelGoodPlaceStableMatching
import Langlands.Shimura.Unitary.HarrisClozelTraceFamily
import Langlands.Shimura.Unitary.LinearLevelUnitTwistedOrbital

noncomputable section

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

/-- The linear spherical test in the local coordinates of the rational division group. -/
def sphericalDivisionFunction (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) :
    Gv → ℂ := complexHeckeFunction φ ∘ divisionRationalChartContinuousEquiv D c

variable (mG : Measure (PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr (rationalPrimePlace p))))
  (mU : Measure (UnitaryPoints p D)) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
  [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]

/-- A stable match of spherical tests gives matching for every regular rational norm
fibre at the corresponding place. -/
theorem isMatchingAt_of_unitaryStableMatching
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1)
    {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)}
    (hf : UnitaryStableMatching c f φ) :
    IsMatchingAt D (.inr P) mG mU (sphericalDivisionFunction D p c φ) (complexHeckeFunction f) := by
  let e := divisionRationalChartContinuousEquiv D c
  have hH : (Measure.map e mG).IsHaarMeasure := e.isHaarMeasure_map mG
  have hHr : (Measure.map e mG).IsMulRightInvariant := isMulRightInvariant_map e mG
  have hvol : Measure.map e mG (linearLevel K n p : Set H) = 1 := by
    rw [Measure.map_apply (show Measurable ⇑e from e.continuous.measurable) (linearLevel_isOpen K n p).measurableSet,
      show (⇑e) ⁻¹' (linearLevel K n p : Set H) = (divisionRationalChartLevel D c : Set Gv)
        from Set.ext fun y => (mem_divisionRationalChartLevel_iff_linearLevel D c y).symm]
    exact hG
  have ht := continuous_divisionRationalLocalTwist D (.inr P)
  have he : ∀ y, e (divisionRationalLocalTwist D (.inr P) y) = chartTwist c (e y) :=
    divisionRationalChartContinuousEquiv_twist D c
  have ht' : Continuous (chartTwist c) := by
    have he' : ⇑(chartTwist c) = e ∘ divisionRationalLocalTwist D (.inr P) ∘ e.symm := by
      funext x
      simp only [Function.comp_apply, he, e.apply_symm_apply]
    rw [he']
    exact e.continuous.comp (ht.comp e.symm.continuous)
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
  have hm : MatchesOnFibre (chartTwist c) (chartUnit c)
      (chartUnit c (chartDiagonalUnitaryPoint D p ha)) (Measure.map e mG) mU
      (complexHeckeFunction φ) (complexHeckeFunction f) := by
    intro hθ hp hC hj hrange hjθ y hy sD sU g hg
    exact isStableFibreMatching_of_chart c (isUnitaryRegular_chartDiagonalUnitaryPoint D p ha c hr)
      hθ hp hC hj hrange hjθ hy ht' sD sU g hg
      (isChartOrbitalMatch_diagonal D p ha c hr hf (Measure.map e mG) mU hvol hU)
  exact MatchesOnFibre.pullback ht e he heq (divisionRationalChartContinuousEquiv_inclusion D c) hm
    (divisionRationalLocalTwist_twist D (.inr P))
    (divisionRationalLocalTwist_localPoint D ha (.inr P))
    (commute_of_commute_divisionRationalLocalPoint D hr (.inr P))
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inr P))
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D (.inr P))
    (divisionRationalLocalTwist_unitaryDivisionInclusion D (.inr P)) hy₀ rD rU gU hgU

/-- Specialization of the spherical fundamental lemma to the local trace identity. -/
theorem isMatchingAt_spherical (hFL : UnitarySphericalFundamentalLemma)
    (hunr : IsUnramifiedAt P K) (B : UnitarySphericalBaseChange c)
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1)
    (φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)) :
    IsMatchingAt D (.inr P) mG mU (sphericalDivisionFunction D p c φ)
      (complexHeckeFunction (B.hom φ)) :=
  isMatchingAt_of_unitaryStableMatching D p c mG mU hG hU (hFL E K A n D p c hunr B φ)

end Langlands.Shimura.HarrisClozel
