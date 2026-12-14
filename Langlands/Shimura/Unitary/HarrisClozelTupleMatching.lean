import Langlands.Shimura.Unitary.HarrisClozelTupleBaseChange

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart Langlands.Unramified Langlands.Correspondence
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData FiniteUnitary

section Split
variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {w : Global.FinitePlace F} {r : ℕ}
  (s : CompletedAlgebra F A w ≃ₐ[FiniteCompletion F w]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F w))
  (m : Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w))) [m.IsHaarMeasure]

local notation "G" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)
local notation "P" => CompletionPadic.padicField w
local notation "e" => matrixMulEquiv A w r s
local notation "J" => integralOpenSubgroup A w r s
local notation "hc" => isCompact_integralOpenSubgroup A w r s
local notation "C" => HeckeAlgebra.Corner m J hc
local notation "H" => LevelHeckeAlgebra ℚ (sphericalSubgroup P r)

/-- The rational spherical test in the Haar corner of a split division factor. -/
def splitTupleCorner : H →+* C :=
  (rationalCorner J hc m).comp (levelPullback e (mem_integralOpenSubgroup_iff A w r s)).toRingHom

theorem splitTupleCorner_apply (hm : m (J : Set G) = 1) (b : H) (x : G) :
    splitTupleCorner s m b x = complexHeckeFunction b (e x) := by
  change rationalCorner J hc m (levelPullback e (mem_integralOpenSubgroup_iff A w r s) b) x = _
  rw [rationalCorner_apply, Measure.real, hm, ENNReal.toReal_one, Complex.ofReal_one,
    inv_one, one_mul]
  rfl

end Split

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {p r : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E F A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c)
  (mU : Measure (UnitaryPoints p D)) [mU.IsHaarMeasure]

local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P
local notation "U" => UnitaryPoints p D
local notation "CU" => HeckeAlgebra.Corner mU (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c)

/-- Transfer the product of a tuple of spherical tests to the unitary Haar corner. -/
def unitaryTupleCorner : CompletionTests F r p →* CU :=
  ((rationalCorner (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) mU).toMonoidHom.comp
    B.hom.toMonoidHom).comp (completionProductHom F r p)

omit [IsScalarTower E F A] in
theorem unitaryTupleCorner_apply (hm : mU (unitaryLevel c : Set U) = 1)
    (a : CompletionTests F r p) (x : U) :
    unitaryTupleCorner c B mU a x = complexHeckeFunction (B.hom (completionProduct a)) x := by
  change rationalCorner (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c) mU
    (B.hom (completionProduct a)) x = _
  change mU (unitaryLevelOpenSubgroup c : Set U) = 1 at hm
  rw [rationalCorner_apply, Measure.real, hm, ENNReal.toReal_one, Complex.ofReal_one,
    inv_one, one_mul]

variable [FiniteDimensional F A] [FiniteDimensional E A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [Algebra ℚ (Adeles E)]
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Gv" => PlaceGroupPoints ℚ (divisionRationalGroup D) (.inr P)

/-- Local spherical matching with a separate Hecke test at every CM completion. -/
theorem isMatchingAt_tuple {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E P)
    (φ : ∀ v : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr v) → ℂ)
    (a : CompletionTests F r p) (mD : ∀ w : W, Measure (PlaceGroupPoints F Gd (.inr w.1)))
    [∀ w, (mD w).IsHaarMeasure]
    (hD : ∀ w : W, mD w (integralOpenSubgroup A w.1 r (c.charts w) : Set _) = 1)
    (hφ : ∀ w : W, φ w.1 = fun x => splitTupleCorner (c.charts w) (mD w) (a w) x)
    (mG : Measure Gv) [mG.IsHaarMeasure] [mG.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hFL : UnitarySphericalFundamentalLemma) (hunr : IsUnramifiedAt P F)
    (hG : mG (divisionRationalChartLevel D c : Set Gv) = 1)
    (hU : mU (unitaryLevel c : Set U) = 1) :
    IsMatchingAt D (.inr P) mG mU (divisionPrimeProduct D P σ φ)
      (fun x => unitaryTupleCorner c B mU a x) := by
  have he : divisionPrimeProduct D P σ φ = sphericalDivisionFunction D p c (completionProduct a) := by
    funext y
    rw [divisionPrimeProduct_eq]
    let g := divisionRationalChartUnits D c y
    change _ = ((∏ u : W, (a u).1 (completionProjection u g : CompletionCoset u r) : ℚ) : ℂ)
    rw [Rat.cast_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    change _ = complexHeckeFunction (a w) (completionProjection w (divisionRationalChartUnits D c y))
    rw [completionProjection_division, hφ w]
    exact splitTupleCorner_apply _ _ (hD w) _ _
  rw [he, funext (unitaryTupleCorner_apply c B mU hU a)]
  exact isMatchingAt_spherical D p c mG mU hFL hunr B hG hU _

end Langlands.Shimura.HarrisClozel
