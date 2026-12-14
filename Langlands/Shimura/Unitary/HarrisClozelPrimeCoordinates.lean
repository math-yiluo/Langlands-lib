import Langlands.Shimura.Unitary.HarrisClozelSplitStandard
import Langlands.Shimura.Unitary.HarrisClozelSphericalProducts
import Langlands.ClassFieldTheory.Global.CompletionTower
import Langlands.Global.Arithmetic.HarrisProposition48PrimeInductionStagesProof

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.JacquetLanglands Langlands.Automorphic.Unramified.WeakInduction
open scoped TensorProduct CategoryTheory.MonObj NumberField Classical

namespace Langlands.Shimura.HarrisClozel
open scoped PlaceFactor
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma FiniteAlgebraUnits.PlaceChart

section Tower

variable {K : Type} [Field K] [NumberField K]
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra K E] [Algebra K F] [IsScalarTower K E F] [Algebra K A] [IsScalarTower K E A] [IsScalarTower K F A]

theorem placeTensorEquiv_tower (q : Global.FinitePlace K)
    (v : FinitePlacesAbove E q) (w : FinitePlacesAbove F v.1)
    (x : q.adicCompletion K ⊗[K] A) :
    PlaceTensor.placeTensorEquiv v.1 A (PlaceTensor.placeTensorEquiv q A x v) w =
      PlaceTensor.placeTensorEquiv q A x (finitePlacesAboveTower q ⟨v, w⟩) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, hx, hy]
    rfl
  | tmul a b =>
    rw [PlaceTensor.placeTensorEquiv_tmul, PlaceTensor.placeTensorEquiv_tmul,
      PlaceTensor.placeTensorEquiv_tmul]
    have : w.1.asIdeal.LiesOver q.asIdeal := (finitePlacesAboveTower q ⟨v, w⟩).2
    rw [← RingHom.comp_apply, Langlands.ClassFieldTheory.Global.CompletionTower.completionMap_comp]
    rfl

end Tower

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [FiniteDimensional F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "GQ" => divisionRationalGroup D

variable (q : Global.FinitePlace ℚ)

/-- The direct local coordinate at a CM place above a rational prime. -/
def primeDivisionFactor (w : FinitePlacesAbove F q) (y : PlaceGroupPoints ℚ GQ (.inr q)) :
    PlaceGroupPoints F Gd (.inr w.1) :=
  (FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1))).symm
    (PlaceTensor.placeUnitsEquiv (K := F) q A
      (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q)) y) w)

variable [FiniteDimensional E A]

theorem primeDivisionFactor_tower (v : FinitePlacesAbove E q) (w : FinitePlacesAbove F v.1)
    (y : PlaceGroupPoints ℚ GQ (.inr q)) :
    primeDivisionFactor D q (finitePlacesAboveTower q ⟨v, w⟩) y =
      finiteDivisionFactors (F := F) (A := A) v.1 (placeFactorsEquiv D q y v) w := by
  let e := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1))
  apply congrArg e.symm
  apply Units.ext
  change _ = PlaceTensor.placeTensorEquiv v.1 A (placeFactorsEquiv D q y v).val w
  exact (placeTensorEquiv_tower q v w
    (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr q)) y).val).symm

theorem divisionPrimeProduct_eq {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E q)
    (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ)
    (y : PlaceGroupPoints ℚ GQ (.inr q)) :
    divisionPrimeProduct D q σ φ y =
      ∏ w : FinitePlacesAbove F q, φ w.1 (primeDivisionFactor D q w y) := by
  rw [← Fintype.prod_equiv (finitePlacesAboveTower (E := E) q) _ _ (fun _ => rfl),
    Fintype.prod_sigma]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [primeDivisionFactor_tower]
  rfl

variable {p : ℕ} [Fact p.Prime]
local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))

omit [FiniteDimensional E A] [IsScalarTower E F A] in
theorem completionProjection_division (w : W) (y : PlaceGroupPoints ℚ GQ (.inr P)) :
    completionProjection w (divisionRationalChartUnits D c y) =
      matrixMulEquiv A w.1 r (c.charts w) (primeDivisionFactor D P w y) := by
  let e := FiniteAlgebraUnits.affinePointsEquiv (Module.finBasis F A) (placeCompletion F (.inr w.1))
  apply Units.ext
  change _ = c.charts w (e (e.symm _)).val
  exact congrArg (fun z => c.charts w z.val) (e.apply_symm_apply
    (PlaceTensor.placeUnitsEquiv (K := F) P A
      (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis (placeCompletion ℚ (.inr P)) y) w)).symm

omit [FiniteDimensional E A] [IsScalarTower E F A] in
theorem completionStandard_division (w : W) (i : Fin (r + 2))
    (y : PlaceGroupPoints ℚ GQ (.inr P)) :
    complexHeckeFunction (completionStandard w i) (divisionRationalChartUnits D c y) =
      ∏ u : W, splitStandard (c.charts u) (if u = w then i else 0)
        (primeDivisionFactor D P u y) := by
  let g := divisionRationalChartUnits D c y
  let a (u : W) := rationalStandardHecke (CompletionPadic.padicField (K := F) u.1) r
    (if u = w then i else 0)
  change ((∏ u : W, (a u).1 (completionProjection u g : CompletionCoset u r) : ℚ) : ℂ) = _
  rw [Rat.cast_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  change complexHeckeFunction (a u) (completionProjection u (divisionRationalChartUnits D c y)) = _
  rw [completionProjection_division]
  exact rationalStandardHecke_apply _ _ _ _

theorem divisionPrimeProduct_eq_standard {m : ℕ} (σ : Fin m ≃ FinitePlacesAbove E P)
    (φ : ∀ v : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr v) → ℂ)
    (w : W) (i : Fin (r + 2))
    (hφ : ∀ u : W, φ u.1 = splitStandard (c.charts u) (if u = w then i else 0))
    (y : PlaceGroupPoints ℚ GQ (.inr P)) :
    divisionPrimeProduct D P σ φ y =
      complexHeckeFunction (completionStandard w i) (divisionRationalChartUnits D c y) := by
  rw [divisionPrimeProduct_eq, completionStandard_division]
  exact Finset.prod_congr rfl fun u _ => congrFun (hφ u) _

end Langlands.Shimura.HarrisClozel
