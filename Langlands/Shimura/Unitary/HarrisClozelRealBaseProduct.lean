import Langlands.Shimura.Unitary.HarrisClozelRealBaseDetection
import Langlands.Shimura.Unitary.HarrisClozelSplitFunctions

/-! # Local detection for products of CM tests -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

open NumberField MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization
open scoped CategoryTheory.MonObj NumberField

namespace Langlands.Shimura.HarrisClozel

open Langlands.BaseChange Langlands.HarmonicAnalysis
variable {E F A : Type} [Field E] [NumberField E] [Field F] [NumberField F]
  [Algebra E F] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [FiniteDimensional E A]
  [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  {r : ℕ} {D : CentralSimpleUnitaryData E F A (r + 1)}
open Langlands.Global.AdelicFunctoriality FiniteUnitary KottwitzLocal
open scoped Classical PlaceFactor
attribute [local instance] placeGroupPoints_totallyDisconnectedSpace

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Ge" => divisionGroup (E := E) (A := A)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (R : RealBaseAction D H) (v : Global.FinitePlace E)

/-- The product of CM tests above one place of the real subfield is a detecting test. -/
def RealBaseFactor.DetectsProduct {R : RealBaseAction D H} {v : Global.FinitePlace E}
    (M : RealBaseFactor R v) (φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ) :
    Prop := ∃ f : SchwartzBruhat (PlaceGroupPoints E Ge (.inr v)), M.Detects f ∧
      ∀ x, f x = ∏ w : FinitePlacesAbove F v, φ w.1 (divisionRealBaseFactors v x w)

namespace RealBaseAction

variable [CompleteSpace H] [IsCMField F]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [SecondCountableTopology G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

section Single

variable (hv : ¬ IsSplitPlace E F v)
  (b : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr (placeAbove F v).1) ≃ₜ* G)

local notation "single" => ContinuousMulEquiv.trans (divisionRealBaseNonsplitChart (A := A) v hv) b

/-- At a nonsplit place choose the intertwiner in the given coordinates. Each test with
nonzero twisted trace there detects the same factor after pullback. -/
theorem exists_nonsplitFactor (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (ho : R.OccursAt (placeAbove F v).1 (ρ.comp b.toMulEquiv.toMonoidHom)) :
    ∃ (M : RealBaseFactor R v) (S : V ≃ₗ[ℂ] V),
      (∀ g x, S (ρ (single g) x) = ρ (single (divisionRealBaseLocalTwist D (.inr v) g)) (S x)) ∧
      ∀ (m : Measure G) [m.IsHaarMeasure] (f : SchwartzBruhat G),
        twistedDistribution m ρ ha S.toLinearMap f ≠ 0 →
        ∀ φ : ∀ w : Global.FinitePlace F, PlaceGroupPoints F Gd (.inr w) → ℂ,
          φ (placeAbove F v).1 = f ∘ b → M.DetectsProduct φ := by
  obtain ⟨S, hS⟩ := R.nonsplit v hv (UnitaryOccurrence.isAdmissible_comp b ha)
    (UnitaryOccurrence.isIrreducible_comp b.toMulEquiv hi) ho
  refine ⟨RealBaseFactor.ofChart single ρ S hS, S, hS.2.2.2, ?_⟩
  intro m _ f hf φ hφ
  refine ⟨_, RealBaseFactor.detects_ofChart single ρ S hS ha m f hf, fun x => ?_⟩
  change f (single x) = finiteDivisionProduct v φ
    (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E) (Module.finBasis E A) x)
  rw [finiteDivisionProduct_nonsplit v φ hv, hφ]
  rfl

end Single

section Split

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  (w : Global.FinitePlace F) [hw : w.asIdeal.LiesOver v.asIdeal] (hv : IsSplitPlace E F v)
  (b : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inr w) ≃ₜ* G)
  (ha : IsAdmissible ρ) (hi : ρ.IsIrreducible) (ho : R.OccursAt w (ρ.comp b.toMulEquiv.toMonoidHom))

local notation "pair" => divisionRealBaseSplitChart v D w hv b

/-- Use the external square with exchange for a split pair of CM places. -/
def splitFactor : RealBaseFactor R v :=
  RealBaseFactor.ofChart pair (FiniteTensor.external (fun _ : Fin 2 => ρ))
    (PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm)
    (R.split v w hv b ha hi ho)

/-- Nonvanishing of the exchanged tensor test gives detection for the corresponding
pair of CM functions used in split matching. -/
theorem splitFactor_detectsProduct (m : Measure G) [m.IsHaarMeasure]
    (f : Fin 2 → SchwartzBruhat G)
    (hf : twistedDistribution (Measure.pi fun _ : Fin 2 => m)
      (FiniteTensor.external (fun _ : Fin 2 => ρ))
      (FiniteTensor.isAdmissible_external (fun _ : Fin 2 => ρ) (fun _ => ha))
      (PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm).toLinearMap
      (SchwartzBruhat.piTensor f) ≠ 0) :
    (R.splitFactor v w hv b ha hi ho).DetectsProduct (splitDivisionFunctions D w b f) := by
  refine ⟨_, RealBaseFactor.detects_ofChart pair (FiniteTensor.external (fun _ : Fin 2 => ρ))
    (PiTensorProduct.reindex ℂ (fun _ : Fin 2 => V) (finRotate 2).symm)
    (R.split v w hv b ha hi ho) (FiniteTensor.isAdmissible_external _ (fun _ => ha))
    (Measure.pi fun _ : Fin 2 => m) (SchwartzBruhat.piTensor f) hf, fun x => ?_⟩
  change SchwartzBruhat.piTensor f (pair x) = finiteDivisionProduct v (splitDivisionFunctions D w b f)
    (FiniteAlgebraUnits.affinePointsContinuousEquiv (R := v.adicCompletion E) (Module.finBasis E A) x)
  obtain ⟨h₀, h₁⟩ := splitDivisionFunctions_apply D v w hv b f
  rw [SchwartzBruhat.piTensor_apply, Fin.prod_univ_two, finiteDivisionProduct_split v _ w hv, h₀, h₁]
  rfl

end Split
end RealBaseAction
end Langlands.Shimura.HarrisClozel
