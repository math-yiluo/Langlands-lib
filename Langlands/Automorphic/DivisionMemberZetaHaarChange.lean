import Langlands.Automorphic.DivisionOutsideComponentsZetaComparisonStatement
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.GroupScheme.FiniteAlgebraLocalPointTopology
import Langlands.Representation.RankinSelberg.LocalFactor
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Change of additive Haar measure in a local zeta pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.GroupScheme Langlands.HarmonicAnalysis Langlands.RankinSelberg

section SimpleAlgebra

variable {F B : Type*} [Field F] [Ring B] [Algebra F B] [MeasurableSpace B]

private theorem hasShiftedSimpleZetaValue_scaled {q : ℕ} {absF : F → ℝ} {n : ℕ}
    {meas : Measure B} {Φ f : B → ℂ} {R : RatFunc ℂ} (b : ℝ≥0) (c : ℂ)
    (hR : HasShiftedSimpleZetaValue q absF n meas Φ f R) :
    HasShiftedSimpleZetaValue q absF n (b • meas) (fun x => c * Φ x) f
      (RatFunc.C (((b : ℝ) : ℂ) * c) * R) := by
  have hintegrand (s : ℂ) :
      simpleZetaIntegrand absF n (fun x => c * Φ x) f s =
        fun x => c * simpleZetaIntegrand absF n Φ f s x := by
    funext x
    simp only [simpleZetaIntegrand, mul_assoc]
  obtain ⟨⟨a, ha⟩, hcontinue⟩ := hR
  refine ⟨⟨a, fun s hs => ?_⟩, ?_⟩
  · rw [hintegrand]
    exact ((ha s hs).const_mul c).smul_measure_nnreal
  have hintegral :
      (fun s => simpleZetaIntegral absF n (b • meas) (fun x => c * Φ x) f
        (s + simpleZetaShift n)) =
      fun s => (((b : ℝ) : ℂ) * c) *
        simpleZetaIntegral absF n meas Φ f (s + simpleZetaShift n) := by
    funext s
    simp only [simpleZetaIntegral, hintegrand, integral_smul_nnreal_measure,
      integral_const_mul, NNReal.smul_def, Complex.real_smul, mul_assoc]
    exact mul_left_comm _ _ _
  rw [hintegral]
  exact hasRationalContinuation_const_mul _ hcontinue

end SimpleAlgebra

/-- Two additive Haar measures `meas`, `meas'` on `E_w ⊗[E] A` differ by a positive scalar `b`.
With the character fixed, a local zeta pair `R`, `R'` for `meas` is carried to the pair
`C(b) R`, `C(b²) R'` for `meas'`. The dual integral uses the measure twice, in the Fourier
transform and in integration against the zeta weight. -/
def DivisionMemberZetaHaarChangeStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (A : Type) [Ring A] [Algebra E A]
    [FiniteDimensional E A]
    (hG' : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))
    (w : Langlands.Global.FinitePlace E) (ψ : UnitaryAdditiveCharacter (FiniteCompletion E w))
    (n : ℕ)
    (T : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E
      (FiniteAlgebraUnits.groupScheme (Module.finBasis E A)))))
    (meas meas' : @Measure (FiniteCompletion E w ⊗[E] A) (placeBorel w)),
    IsPlaceAddHaarMeasure w meas → IsPlaceAddHaarMeasure w meas' →
    ∃ b : ℝ≥0, 0 < b ∧ meas' = b • meas ∧ ∀ R R' : RatFunc ℂ,
      IsMemberZetaPair hG' w ψ n T meas R R' →
      IsMemberZetaPair hG' w ψ n T meas'
        (RatFunc.C ((b : ℝ) : ℂ) * R)
        (RatFunc.C (((b : ℝ) : ℂ) * ((b : ℝ) : ℂ)) * R')

set_option maxHeartbeats 800000 in
/-- Changing the additive Haar measure scales the direct and dual continuations by `b`
and `b²`, respectively. -/
theorem divisionMemberZetaHaarChange : DivisionMemberZetaHaarChangeStatement := by
  intro E _ _ A _ _ _ hG' w ψ n T meas meas' hHaar hHaar'
  let F := FiniteCompletion E w
  let B := F ⊗[E] A
  let : TopologicalSpace B := moduleTopology F B
  let : IsModuleTopology F B := ⟨rfl⟩
  let : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup F B
  let : MeasurableSpace B := borel B
  let : BorelSpace B := ⟨rfl⟩
  let : LocallyCompactSpace F :=
    AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace E w
  let : SecondCountableTopology F := finiteCompletion_secondCountableTopology E w
  obtain ⟨_, ⟨e⟩⟩ := FiniteAlgebraUnits.exists_coordinateHomeomorph F (C := B)
  let : LocallyCompactSpace B := e.locallyCompactSpace_iff.mpr inferInstance
  let : SecondCountableTopology B := e.secondCountableTopology
  let : meas.IsAddHaarMeasure := hHaar
  let : meas'.IsAddHaarMeasure := hHaar'
  let b := Measure.addHaarScalarFactor meas' meas
  have hb : 0 < b := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure meas' meas
  have hscale : meas' = b • meas := Measure.isAddLeftInvariant_eq_smul meas' meas
  refine ⟨b, hb, hscale, ?_⟩
  intro R R' hpair
  obtain ⟨Φ, f, hf, hR, hR'⟩ := hpair
  rw [hscale]
  refine ⟨Φ, f, hf, ?_, ?_⟩
  · simpa only [one_mul, mul_one] using hasShiftedSimpleZetaValue_scaled b 1 hR
  have hFourier :
      simpleFourier ψ n (b • meas) (Φ : B → ℂ) =
        fun y => ((b : ℝ) : ℂ) * simpleFourier ψ n meas (Φ : B → ℂ) y := by
    funext y
    simp only [simpleFourier, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [hFourier]
  exact hasShiftedSimpleZetaValue_scaled b _ hR'

end Langlands.Automorphic.DivisionHeckeClass
