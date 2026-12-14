import Langlands.Shimura.Unitary.HarrisClozelPrimeCoordinates

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.Unramified Langlands.Correspondence
open Langlands.Hecke Langlands.JacquetLanglands
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData

private theorem complex_one {G : Type*} [Group G] (J : Subgroup G) (x : G) :
    complexHeckeFunction (1 : LevelHeckeAlgebra ℚ J) x =
      (J : Set G).indicator (fun _ => (1 : ℂ)) x := by
  have hx : ((1 : G) : G ⧸ J) = (x : G ⧸ J) ↔ x ∈ J := by
    rw [QuotientGroup.eq, inv_one, one_mul]
  simp only [complexHeckeFunction, LevelHeckeAlgebra.one_def, unitElement_coe,
    Finsupp.single_apply, Set.indicator_apply, SetLike.mem_coe]
  by_cases h : x ∈ J <;> simp [hx, h]

private theorem standard_zero {l : ℕ} [Fact l.Prime] (K : PadicField l) (r : ℕ)
    (x : GeneralLinear (r + 1) K.Carrier) :
    complexHeckeFunction (rationalStandardHecke K r 0) x =
      if x ∈ sphericalSubgroup K r then 1 else 0 := by
  let _ := K.canonicalGeneralLinearTopology (r + 1)
  rw [rationalStandardHecke_apply, standardHeckeElement_apply, standardDiagonal_zero,
    TestFunction.doubleCosetSet_one, Set.indicator_apply]
  exact if_congr Iff.rfl rfl rfl

variable {F : Type} [Field F] [NumberField F] {p r : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P
local notation "L" => LinearPoints F (r + 1) p
local notation "J" => linearLevel F (r + 1) p

theorem completionStandard_zero (w : W) : completionStandard (r := r) w 0 = 1 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    apply Rat.cast_injective (α := ℂ)
    change complexHeckeFunction (completionStandard w 0) g =
      complexHeckeFunction (1 : LevelHeckeAlgebra ℚ J) g
    rw [complex_one, Set.indicator_apply]
    let a (u : W) := rationalStandardHecke (CompletionPadic.padicField (K := F) u.1) r 0
    simp only [completionStandard, ite_self]
    change ((∏ u : W, (a u).1 (completionProjection u g : CompletionCoset u r) : ℚ) : ℂ) = _
    rw [Rat.cast_prod]
    trans ∏ u : W, if completionProjection u g ∈
        sphericalSubgroup (CompletionPadic.padicField (K := F) u.1) r then (1 : ℂ) else 0
    · exact Finset.prod_congr rfl fun u _ => standard_zero _ r _
    rw [Fintype.prod_boole]
    exact if_congr (mem_linearLevel_iff_completion g).symm rfl rfl

variable {E A : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {D : CentralSimpleUnitaryData E F A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c)
local notation "U" => UnitaryPoints p D

/-- The transfer of the standard test varying one CM completion. -/
def unitaryStandardTest (w : W) (i : Fin (r + 2)) : SchwartzBruhat U :=
  rationalTest (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c)
    (B.hom (completionStandard w i))

omit [IsScalarTower E F A] in
theorem unitaryStandardTest_zero (w : W) : unitaryStandardTest c B w 0 =
    TestFunction.subgroupIndicator (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) := by
  unfold unitaryStandardTest
  rw [completionStandard_zero, map_one]
  apply Subtype.ext
  funext x
  exact complex_one (unitaryLevel c) x

variable [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Gv" => PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr P)

theorem isMatchingAt_standard {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E P)
    (φ : ∀ v : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr v) → ℂ)
    (w : W) (i : Fin (r + 2))
    (hφ : ∀ u : W, φ u.1 = splitStandard (c.charts u) (if u = w then i else 0))
    (mG : Measure Gv) (mU : Measure U) [mG.IsHaarMeasure] [mU.IsHaarMeasure]
    [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hFL : UnitarySphericalFundamentalLemma) (hunr : IsUnramifiedAt P F)
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1) :
    IsMatchingAt D (.inr P) mG mU (divisionPrimeProduct D P σ φ) (unitaryStandardTest c B w i) := by
  have he : divisionPrimeProduct D P σ φ = sphericalDivisionFunction D p c (completionStandard w i) :=
    funext (divisionPrimeProduct_eq_standard D c σ φ w i hφ)
  rw [he]
  exact isMatchingAt_spherical D p c mG mU hFL hunr B hG hU _

end Langlands.Shimura.HarrisClozel
