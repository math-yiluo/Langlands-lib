import Langlands.Shimura.Unitary.HarrisClozelStandardMatching

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Hecke Langlands.Automorphic
open FiniteAlgebraUnits.PlaceChart
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal KottwitzUnramified UnitaryFundamentalLemma LevelHecke CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [DivisionRing A]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {p r : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E F A (r + 1)}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) (r + 1))
  (B : UnitarySphericalBaseChange c)
  {V : ModuleCat ℂ} (τ : Representation ℂ (UnitaryPoints p D) V)
  (hτ : IsSmooth τ) (mU : Measure (UnitaryPoints p D)) [mU.IsHaarMeasure]

local notation "P" => rationalPrimePlace p
local notation "W" => FinitePlacesAbove F P

omit [IsScalarTower E F A] in
theorem unitaryStandard_integrated (w : W) (i : Fin (r + 2)) (z : ℂ) :
    integratedAction mU τ hτ (unitaryStandardTest c B w i) =
        z • integratedAction mU τ hτ (unitaryStandardTest c B w 0) ↔
      ∀ v : fixedVectors τ (unitaryLevel c),
        (changeCoefficientRing (unitaryLevel c) (algebraMap ℚ ℂ)
          (B.hom (completionStandard w i))) • v = z • v := by
  rw [unitaryStandardTest_zero]
  exact (scalar_iff_integrated (unitaryLevelOpenSubgroup c) (unitaryLevel_isCompact c)
    (B.hom (completionStandard w i)) mU τ hτ z).symm

variable [FiniteDimensional F A]
  {Y : FinitePlacesAbove F (rationalPrimePlace p) → ModuleCat ℂ}
  (ρ : ∀ w : FinitePlacesAbove F (rationalPrimePlace p),
    Representation ℂ (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1)) (Y w))
  (hρ : ∀ w, IsSmooth (ρ w))
  (mD : ∀ w : FinitePlacesAbove F (rationalPrimePlace p),
    Measure (PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w.1)))
  [∀ w, (mD w).IsHaarMeasure]

/-- The two integrated actions at each index are multiples of their index-zero actions
by a common scalar. The tests use the given chart and base-change homomorphism. -/
def HasIntegratedBaseChangeScalars : Prop :=
  ∀ (w : W) (i : Fin (r + 2)), ∃ z : ℂ,
    integratedAction mU τ hτ (unitaryStandardTest c B w i) =
      z • integratedAction mU τ hτ (unitaryStandardTest c B w 0) ∧
    integratedAction (mD w) (ρ w) (hρ w) (splitStandardTest (c.charts w) i) =
      z • integratedAction (mD w) (ρ w) (hρ w) (splitStandardTest (c.charts w) 0)

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable (π : ∀ w : FinitePlacesAbove F (rationalPrimePlace p), LocalRealization F (r + 1) w.1)
  (hπ : ∀ w : FinitePlacesAbove F (rationalPrimePlace p), IsSplitLocalTransfer (A := A) w.1
    (ModuleCat.of ℂ (π w).Space) (π w).representation (Y w) (ρ w))

include hπ in
theorem isUnramifiedBaseChange_iff_integrated (hunr : IsUnramifiedAt P F)
    (hirr : τ.IsIrreducible) (hadm : IsAdmissible τ) :
    IsUnramifiedBaseChange c τ π ↔
      fixedVectors τ (unitaryLevel c) ≠ ⊥ ∧
      (∀ w : W, fixedVectors (ρ w) (integralOpenSubgroup A w.1 r (c.charts w)).toSubgroup ≠ ⊥) ∧
      HasIntegratedBaseChangeScalars c B τ hτ mU ρ hρ mD := by
  rw [isUnramifiedBaseChange_iff_common c τ B π hunr hirr hadm]
  refine and_congr_right' (and_congr (forall_congr' fun w => ?_) ?_)
  · exact (splitStandard_fixed (c.charts w) (π w) (hπ w)).symm
  · refine forall_congr' fun w => forall_congr' fun i => exists_congr fun z => ?_
    exact and_congr (unitaryStandard_integrated c B τ hτ mU w i z).symm
      (splitStandard_integrated (c.charts w) (π w) (hπ w) (mD w) (hρ w) i z).symm

end Langlands.Shimura.HarrisClozel
