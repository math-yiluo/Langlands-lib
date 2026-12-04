import Langlands.Cohomology.InverseLimit.AdicCochains
import Langlands.Shimura.PEL.HarrisCoefficientPrimeValuation
import Mathlib.RingTheory.Finiteness.Cardinality

/-! # Finite Harris coefficient cochains and the inverse limit of their reductions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField
open Langlands.Global Langlands.Shimura.Coefficients Langlands.Cohomology.DivisibleSystem
open scoped TensorProduct

variable (K : Type) [Field K] [NumberField K] (p : Langlands.Global.FinitePlace ℚ)

set_option hygiene false in
local notation "R" => HarrisCoefficientIntegers K p
set_option hygiene false in
local notation "ℓ" => harrisCoefficientPrime p

/-- In a finitely generated Harris coefficient module, each reduction modulo a power of the
coefficient prime is finite. -/
theorem finite_harrisCoefficientReduction (M : ModuleCat.{0} R) [Module.Finite R M] (r : ℕ) :
    Finite ((reductionTower ℓ M).obj (op r)) := by
  let S := HarrisEllCoefficientRing p K r
  have : Finite S := harrisEllCoefficientRing_finite p K r
  have : Module.Finite S (S ⊗[R] M) := inferInstance
  have : Finite (S ⊗[R] M) := Module.finite_of_finite S
  have : Finite ((Coefficients.AdicSystem.tensorPower (Ideal.span {(ℓ : R)}) r).obj M) := this
  let e := reductionTensorIso ℓ M r
  exact Finite.of_injective e.hom ((ModuleCat.mono_iff_injective e.hom).mp inferInstance)

variable {I : Type*} {c : ComplexShape I} (C : HomologicalComplex (ModuleCat.{0} R) c)

/-- For a complex of finitely generated Harris coefficient modules, the limit of the homologies
of the reductions is the homology of the integral complex. -/
def harrisCoefficientCochainReductionLimitIso (hC : ∀ i, Module.Finite R (C.X i)) (q : I) :
    limit (reductionTower ℓ C ⋙ HomologicalComplex.homologyFunctor (ModuleCat.{0} R) c q) ≅
      C.homology q := by
  have : NeZero ℓ := ⟨harrisCoefficientPrime_ne_zero p⟩
  have : IsAdicComplete (Ideal.span {(ℓ : R)}) R :=
    isAdicComplete_harrisCoefficientIntegers ℓ K (harrisCoefficientPrime_mem p)
  refine reductionCohomologyLimitIso ℓ C (fun i => ?_) (fun r i => ?_) q
  · have := hC i
    exact ValuationTheory.DiscreteValuationField.isAdicComplete_of_moduleFinite _
  · have := hC i
    exact finite_harrisCoefficientReduction K p (C.X i) r

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
