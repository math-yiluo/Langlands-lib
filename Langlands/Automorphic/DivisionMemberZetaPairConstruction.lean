import Langlands.Automorphic.DivisionMemberRankOneZetaCoefficient
import Langlands.Automorphic.DivisionZetaLocalFourier
import Langlands.Automorphic.DivisionZetaPlaceContinuations
import Langlands.Representation.GodementJacquet.SimpleAlgebra.NonzeroCompactZetaTest

/-! # A local zeta pair with a nonzero constant direct value -/

noncomputable section

open CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.CentralSimple Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis
open Langlands.RankinSelberg Langlands.GodementJacquet.SimpleAlgebra Langlands.Automorphic.DivisionZeta

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A] [IsSimpleRing A] (p : FinitePlace F)

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "K" => FiniteCompletion F p
local notation "B" => FiniteCompletion F p ⊗[F] A
local notation "D" => CompletionPadic.topologicalData p
local notation "n" => reducedDegree F A
local notation "χ" => finiteZetaCharacter F p
local notation "addMeasure" => finiteZetaAddHaar F A p

private local instance algebraTop : TopologicalSpace B := moduleTopology K B
private local instance algebraBorel : MeasurableSpace B := placeBorel p

/-- A fixed normalized coefficient of the local model has a compact open direct test
with nonzero zeta value, together with a continuation for its exact Fourier dual. -/
theorem exists_finiteZeta_test_pair
    (hA : NonsplitAbsolutelyCuspidalZetaDataStatement) (hB : IdempotentInductionZetaDataStatement)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Bˣ V)
    (hπ : IsAdmissible π) (hirr : π.IsIrreducible)
    (f : B → ℂ) (hf : f ∈ simpleCoefficients π) (h₁ : ∀ᶠ u : Bˣ in nhds 1, f u.val = 1) :
    ∃ (C : Set B) (φ : SchwartzBruhat B) (R Rd : RatFunc ℂ),
      IsCompact C ∧ IsOpen C ∧ 1 ∈ C ∧
      (∀ x ∈ C, IsUnit x ∧ f x = 1 ∧ (D).normalizedAbs (LinearMap.det (LinearMap.mulLeft K x)) = 1) ∧
      (φ : B → ℂ) = C.indicator (fun _ => 1) ∧ R ≠ 0 ∧
      HasShiftedSimpleZetaValue (D).residueCardinality (D).normalizedAbs n addMeasure φ f R ∧
      HasShiftedSimpleZetaValue (D).residueCardinality (D).normalizedAbs n addMeasure
        (simpleFourier χ n addMeasure φ) (fun x => f (Ring.inverse x)) Rd := by
  have hμ : IsPlaceAddHaarMeasure p addMeasure := finiteZetaAddHaar_isAddHaar F A p
  letI : (addMeasure).IsAddHaarMeasure := hμ
  obtain ⟨C, φ, hCc, hCo, hC₁, hCspec, hφ, hRd₀, hR₀⟩ :=
    nonzeroCompactZetaTest (CompletionPadic.residuePrime p)
      (CompletionPadic.padicField p) D B addMeasure n f h₁
  obtain ⟨R, Rd, hR, hRd⟩ := divisionZetaPlaceContinuations F A p hA hB χ addMeasure hμ V π hπ hirr φ f hf
  have hRne : R ≠ 0 := (HasRationalContinuation.unique (D).residueCardinality_gt_one hR.2 hR₀.2).symm ▸ hRd₀
  exact ⟨C, φ, R, Rd, hCc, hCo, hC₁, hCspec, hφ, hRne, hR, hRd⟩

end Langlands.Automorphic.DivisionHeckeClass
