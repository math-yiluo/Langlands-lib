import Langlands.Shimura.Unitary.HarrisClozelLevelCharacter
import Langlands.Shimura.Unitary.HarrisClozelIntegratedBaseChange
import Langlands.TraceFormula.ChartedCornerTrace
import Langlands.Representation.Unramified.SphericalHeckeCommutativity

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
  (m : Measure (UnitaryPoints p D)) [m.IsHaarMeasure]

local notation "P" => rationalPrimePlace p
local notation "K" => unitaryLevelOpenSubgroup c
local notation "C" => HeckeAlgebra.Corner m K (unitaryLevel_isCompact c)

/-- The rational linear Hecke character obtained by pulling the fixed-line character
back along spherical base change. -/
def transferCharacter (χ : C →ₐ[ℂ] ℂ) : LevelHeckeAlgebra ℚ (linearLevel F (r + 1) p) →+* ℂ :=
  (rationalCharacter K (unitaryLevel_isCompact c) m χ).comp B.hom.toRingHom

variable {V : ModuleCat ℂ} (τ : Representation ℂ (UnitaryPoints p D) V)

omit [IsScalarTower E F A] in
theorem transferCharacter_integrated (hτ : IsSmooth τ) (χ : C →ₐ[ℂ] ℂ)
    (hχ : ∀ (f : C) (x : fixedVectors τ (unitaryLevel c)),
      cornerAction m τ hτ K (unitaryLevel_isCompact c) f x = χ f • x)
    (w : FinitePlacesAbove F P) (i : Fin (r + 2)) :
    integratedAction m τ hτ (unitaryStandardTest c B w i) =
      transferCharacter c B m χ (completionStandard w i) •
        integratedAction m τ hτ (unitaryStandardTest c B w 0) := by
  rw [unitaryStandardTest_zero]
  exact rationalCharacter_integrated K (unitaryLevel_isCompact c) m χ τ hτ hχ
    (B.hom (completionStandard w i))

include m in
theorem unitary_finrank_fixedVectors_le_one (hunr : IsUnramifiedAt P F)
    (hirr : τ.IsIrreducible) (hadm : IsAdmissible τ) :
    Module.finrank ℂ (fixedVectors τ (unitaryLevel c)) ≤ 1 := by
  by_cases h : fixedVectors τ (unitaryLevel c) = ⊥
  · rw [h, finrank_bot]
    exact Nat.zero_le _
  have comm : ∀ f g : C, f * g = g * f := by
    intro f g
    let e := LevelCorner.algEquiv m K (unitaryLevel_isCompact c)
    obtain ⟨a, rfl⟩ := e.surjective f
    obtain ⟨b, rfl⟩ := e.surjective g
    rw [← map_mul, ← map_mul, unitaryHecke_mul_comm c a b hunr]
  exact le_of_eq (finrank_fixedVectors_eq_one_of_corner_comm m τ hadm.1 K
    (unitaryLevel_isCompact c) comm hirr (hadm.2 K) h)

end Langlands.Shimura.HarrisClozel

open Langlands.Unramified Langlands.Correspondence
namespace Langlands.Shimura.HarrisClozel
open KottwitzLocal FiniteUnitary

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  {w : Global.FinitePlace F} {r : ℕ}
  (s : CompletedAlgebra F A w ≃ₐ[FiniteCompletion F w]
    Matrix (Fin (r + 1)) (Fin (r + 1)) (FiniteCompletion F w))

local notation "G" => PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w)

local instance localGLTopology : TopologicalSpace (FiniteLocalGL F (r + 1) w) :=
  GeneralLinearLocalChart.canonicalTopology F r w
local instance localGLTopologicalGroup : IsTopologicalGroup (FiniteLocalGL F (r + 1) w) :=
  (CompletionPadic.padicField w).canonicalGeneralLinearTopologicalGroup (r + 1)
local instance localGLMeasurable : MeasurableSpace (FiniteLocalGL F (r + 1) w) := borel _
local instance localGLBorel : BorelSpace (FiniteLocalGL F (r + 1) w) := ⟨rfl⟩
local instance localSphericalHaar :
    (Unramified.sphericalHaar (CompletionPadic.padicField w) r).IsHaarMeasure :=
  sphericalHaar_isHaar (CompletionPadic.padicField w) r

theorem split_finrank_fixedVectors_le_one {Y : ModuleCat ℂ} (ρ : Representation ℂ G Y)
    (hirr : ρ.IsIrreducible) (hadm : IsAdmissible ρ) :
    Module.finrank ℂ (fixedVectors ρ (integralOpenSubgroup A w r s).toSubgroup) ≤ 1 :=
  finrank_fixedVectors_le_one_of_chart (splitChart A w r s) (localHaar A w r s)
    (sphericalHaar (CompletionPadic.padicField w) r) (measurePreserving_splitChart A w r s)
    (integralOpenSubgroup A w r s) (isCompact_integralOpenSubgroup A w r s)
    (sphericalOpenSubgroup (CompletionPadic.padicField w) r)
    (sphericalOpenSubgroup_isCompact (CompletionPadic.padicField w) r)
    (mem_integralOpenSubgroup_iff A w r s) ρ hadm hirr
    (sphericalHeckeAlgebra_mul_comm (CompletionPadic.padicField w) r)

end Langlands.Shimura.HarrisClozel
